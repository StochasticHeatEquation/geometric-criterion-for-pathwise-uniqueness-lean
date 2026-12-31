"""Path-port of the frozen C-machine source-only driver (Lean 4.37.0).

Requires Linux x86_64, Python >=3.11, Git, libseccomp.so.2, the stock
Lean release executable at --lean, and sufficient disk/RAM. No project or
Mathlib prebuilt cache. Network is used only for the nine pinned upstream
package source checkouts. Work and audit receipts are always new directories.
This adapter is statically reviewed but must be exercised on the release
copy before its successful result may be claimed.
"""
import argparse, concurrent.futures as cf, graphlib, hashlib, json, os, uuid
import platform, re, shutil, subprocess, sys, threading, time
try:
    import resource
except ImportError:
    resource = None  # source-only verification is supported on Windows
from pathlib import Path as P

ORIGIN = "018e57cc784c471c29e8b07936ead99458107ad9"
LEAN_SHA = "d42bdbe506509e88ecadfef183c0df6f55ddb4dd0c7a9933cb224000c0688490"
LAKE_SHA = "2242a9c340f63af2aab8b8475030e2fcffaa3f24a46ce6851747a797e9e6b429"
SOURCE_LOCK_SHA = "1388ef68804bdc1a3fd84d2e4770c26603f00e007336944049af145bde297b73"
EXPECTED_AXIOMS_SHA = "54b9f7db873778edfa0e41c03835e374338040a039eaea072f5b54d42b2f0d6a"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CONFIG = ("lakefile.toml", "lake-manifest.json", "lean-toolchain")
EXPECTED_MODULES = 17462

def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)

def sha(p):
    with P(p).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def jsonout(p, obj):
    with P(p).open("x", encoding="utf-8") as f:
        json.dump(obj, f, indent=2, sort_keys=True)
        f.write("\n")

def checked_path(root, name):
    require(type(name) is str and name and "\\" not in name and ":" not in name,
            f"Invalid locked path {name!r}")
    p = root / name
    require(not P(name).is_absolute() and ".." not in P(name).parts and
            p.resolve().is_relative_to(root.resolve()) and p.resolve()==p.absolute()
            and p.is_file(), f"Missing, redirected or outside locked path: {name}")
    return p

def verify_source(src):
    v = src/"verification"
    require(sha(v/"source-lock.json")==SOURCE_LOCK_SHA,"Wrong source lock")
    a = json.loads((v/"source-lock.json").read_bytes())
    require(a["origin_frozen_commit"]==ORIGIN and a["root"]=="SHEOriginal" and
            a["proof_modules"]==EXPECTED_MODULES, "Wrong frozen source")
    require(sha(v/"graph.json")==a["graphSHA256"],"Wrong project graph")
    graph = json.loads((v/"graph.json").read_bytes())
    modules = graph["modules"]
    require(graph["root"]=="SHEOriginal" and graph["acyclic"] and
            graph["unused"]==[] and len(modules)==EXPECTED_MODULES,"Wrong closure")
    expected_paths={x["file"] for x in modules.values()} | set(CONFIG) | {
            "LICENSE-SBM","LICENSE-SheTheorem","UPSTREAM.md"}
    require(set(a["files"])==expected_paths, "Source-lock path set differs from closure")
    for name in modules:
        row=modules[name]; require(row["file"]==name.replace(".","/")+".lean",name)
        locked=a["files"][row["file"]]
        require(row["sourceSHA256"]==locked["sha256"] and
                row["gitBlob"]==locked["git_blob"],f"Graph lock disagreement: {name}")
    for name,row in a["files"].items():
        p=checked_path(src,name)
        require(p.stat().st_size==row["bytes"] and sha(p)==row["sha256"],
                f"Source hash mismatch: {name}")
    for name,digest in a["verification_inputs"].items():
        require(sha(checked_path(v,name))==digest,f"Verification input altered: {name}")
    require(sha(v/"expected-axioms.json")==EXPECTED_AXIOMS_SHA,"Wrong axiom expectations")
    expected=json.loads((v/"expected-axioms.json").read_bytes())
    require(len(expected)==27 and all(set(x)==AXIOMS for x in expected.values()),
            "Expected exactly 27 named checks with standard axioms")
    m={n:[i for i in row["imports"] if i in modules] for n,row in modules.items()}
    names=(v/"all-axioms/production-modules.txt").read_text().splitlines()
    require(len(names)==len(set(names))==EXPECTED_MODULES and set(names)==set(m),
            "All-axioms module list differs from graph")
    order=list(graphlib.TopologicalSorter(m).static_order())
    require(len(order)==EXPECTED_MODULES and "SHEOriginal" in m,"Unexpected project graph")
    return a, graph, m, order, expected

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("source",type=P);p.add_argument("work",type=P)
    p.add_argument("--receipts",type=P);p.add_argument("--lean",type=P)
    p.add_argument("--jobs",type=int,default=22)
    p.add_argument("--source-only",action="store_true",
                   help="Hash-check source graph and audit inputs; no build or network")
    p.add_argument("--offline-packages",type=P)
    p.add_argument("--resume",action="store_true")
    p.add_argument("--memory-budget-gib",type=int,default=240)
    q=p.parse_args()
    src=q.source.resolve(strict=True); v=src/"verification"
    locked,g,m,order,expected=verify_source(src)
    print("SOURCE PASS",len(m),SOURCE_LOCK_SHA,flush=True)
    if q.source_only:
        print("Source-only check; no theorem compilation was performed.",flush=True)
        return
    require(sys.flags.optimize==0,"Do not disable runtime validation with python -O")
    require(platform.system()=="Linux" and platform.machine()=="x86_64" and resource is not None,
            "Stock x86_64 Linux compiler required")
    require(1<=q.jobs<=96,"Use 1..96 workers")
    require(q.offline_packages is not None,"Offline source repositories required")
    offline=q.offline_packages.resolve(strict=True)
    require(64<=q.memory_budget_gib<=400,"Invalid memory budget")
    require(q.lean is not None,"Supply --lean for a cold build")
    lean=q.lean.resolve(strict=True); lake=lean.with_name("lake")
    require(lean.name=="lean" and sha(lean)==LEAN_SHA and lake.is_file() and sha(lake)==LAKE_SHA,
            "Wrong Lean 4.37.0 release binary")
    work=q.work.resolve();receipts=(q.receipts or (work/"receipts")).resolve()
    require(work!=src and not src.is_relative_to(work),"Unsafe work directory")
    import fcntl
    state=work/"cold-run.json"
    identity=dict(source=str(src),work=str(work),receipts=str(receipts),
                  offline=str(offline),source_lock=SOURCE_LOCK_SHA,
                  driver=sha(P(__file__)),lean=LEAN_SHA,lake=LAKE_SHA)
    if q.resume:
        require(state.is_file() and json.loads(state.read_bytes())==identity,
                "Resume requires identical, previously initialized cold-run identity")
    else:
        require(not work.exists() and not receipts.exists(),"New cold run requires fresh work and receipts")
        work.mkdir(parents=True)
        jsonout(state,identity)
    lease=(work/"lease").open("a")
    fcntl.flock(lease,fcntl.LOCK_EX|fcntl.LOCK_NB)
    receipts.mkdir(parents=True,exist_ok=q.resume)
    log=receipts/"module-logs";log.mkdir(exist_ok=q.resume)
    require(not (receipts/"result.json").exists(),"Completed run is immutable")
    attempts=receipts/"attempts";attempts.mkdir(exist_ok=True)
    attempt_dir=attempts/(str(int(time.time()))+"-"+uuid.uuid4().hex)
    attempt_dir.mkdir()
    obj=work/"obj";obj.mkdir(exist_ok=q.resume)
    setup=work/"setup";setup.mkdir(exist_ok=q.resume)
    dep=work/"dependency-source";dep.mkdir(exist_ok=q.resume)
    def archive(paths):
        for path in paths:
            if path.exists():
                target=attempt_dir/path.relative_to(work) if path.is_relative_to(work) else attempt_dir/"receipts"/path.relative_to(receipts)
                target.parent.mkdir(parents=True,exist_ok=True)
                require(not target.exists(),"Duplicate quarantine file")
                path.rename(target)
    for f in CONFIG:
        if not (dep/f).exists():shutil.copyfile(src/f,dep/f)
        require(sha(dep/f)==locked["files"][f]["sha256"],"Pinned config changed")
    print("COLD RUN", "resume" if q.resume else "new", str(attempt_dir),flush=True)
    base=dict(os.environ)
    for k in ("LEAN_PATH","LEAN_SRC_PATH","LEAN_SYSROOT","ELAN_TOOLCHAIN"):base.pop(k,None)
    base["PATH"]=str(lean.parent)+os.pathsep+base.get("PATH","")
    base["MATHLIB_NO_CACHE_ON_UPDATE"]="1";base["LEAN_NUM_THREADS"]=str(min(q.jobs+2,24))
    base["GIT_CONFIG_COUNT"]="1";base["GIT_CONFIG_KEY_0"]="protocol.allow";base["GIT_CONFIG_VALUE_0"]="never"
    py=sys.executable
    manifest=json.loads((dep/"lake-manifest.json").read_bytes())
    require(len(manifest["packages"])==9,"Unexpected pinned dependency count")
    require(len({d["name"] for d in manifest["packages"]})==9,"Duplicate dependency")
    dep_pins={}
    print(subprocess.check_output([str(lean),"--version"],env=base,text=True),flush=True)
    jsonout(attempt_dir/"compiler.json",dict(sha256=sha(lean),version=subprocess.check_output(
            [str(lean),"--version"],env=base,text=True).strip(),lakeSHA256=sha(lake),
            platform=platform.platform(),cpu_count=os.cpu_count(),workers=q.jobs,
            memory_budget_gib=q.memory_budget_gib,job_id=os.environ.get("SLURM_JOB_ID")))
    # C deps4.sh checked out the exact revisions into new package source directories.
    # G checkout.py performed these exact pinned shallow network fetches.
    for d in manifest["packages"]:
        name,rev,url=d["name"],d["rev"],d["url"]
        require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_-]*",name) and
                re.fullmatch(r"[0-9a-f]{40}",rev) and
                re.fullmatch(r"https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+",url),
                f"Invalid dependency pin {name}")
        path=dep/".lake/packages"/name
        repo=offline/name
        def git_at(place,*args):
            return subprocess.check_output(["git",*args],cwd=place,env=base,text=True).strip()
        require(repo.is_dir() and git_at(repo,"rev-parse","HEAD")==rev and
                not git_at(repo,"status","--porcelain","--untracked-files=all") and
                not any(repo.rglob("*.olean")) and not (repo/".lake/build").exists(),
                f"Offline input not pure source at exact pin: {name}")
        if not path.exists():
            path.parent.mkdir(parents=True,exist_ok=True)
            subprocess.run(["git","-c","protocol.file.allow=always","clone","--no-local","--depth=1",
                            "--no-checkout",str(repo),str(path)],check=True,env=base)
            git_at(path,"remote","set-url","origin",url)
            git_at(path,"checkout","--detach",rev)
            require(not any(path.rglob("*.olean")),f"Unexpected imported objects {name}")
        require(git_at(path,"rev-parse","HEAD")==rev and not git_at(path,"diff","--name-only") and
                not git_at(path,"diff","--cached","--name-only"),f"Dependency tracked source changed {name}")
        dep_pins[name]={"url":url,"rev":rev}
        print("PIN",name,rev,flush=True)
    jsonout(attempt_dir/"dependency-pins.json",dep_pins)
    lp=subprocess.check_output([str(lake),"env","printenv","LEAN_PATH"],cwd=dep,
                               env=base,text=True).strip()
    lean_lib=lean.parent.parent/"lib/lean"
    require(all(P(k).resolve().is_relative_to(dep.resolve()) or
                P(k).resolve()==lean_lib.resolve() for k in lp.split(os.pathsep)),
            "Dependency object search path outside fresh workspace")
    (attempt_dir/"dependency-path.txt").write_text(lp+"\n")
    depstart=time.time()
    dep_manifest=receipts/"fresh-dependency-build-sha256.json"
    def inventory_dependencies():
        files={}
        for package in (dep/".lake/packages").iterdir():
            build=package/".lake/build"
            if build.is_dir():
                for file in build.rglob("*"):
                    if file.is_file():
                        files[file.relative_to(dep).as_posix()]=sha(file)
        require(files,"No fresh dependency artifacts")
        return files
    if dep_manifest.exists():
        require(q.resume and json.loads(dep_manifest.read_bytes())==inventory_dependencies(),
                "Fresh dependency receipt differs; do not reuse")
    else:
        # Lake may resume only artifacts created inside this same locked cold-run workspace.
        # No cache get, no dependency fetching on the compute node.
        with (attempt_dir/"dependencies.log").open("xb") as f:
            subprocess.run([str(lake),"build","+Mathlib:olean"],cwd=dep,env=base,
                           stdout=f,stderr=subprocess.STDOUT,check=True)
        tmp=attempt_dir/"dependency-manifest.completed.json"
        jsonout(tmp,inventory_dependencies())
        os.replace(tmp,dep_manifest)
    dep_seconds=time.time()-depstart
    require(all(sha(dep/f)==locked["files"][f]["sha256"] for f in CONFIG),
            "Lake changed a pinned config file")
    env=dict(base,LEAN_PATH=str(obj)+os.pathsep+lp,LEAN_SRC_PATH=str(src),
             LEAN_NUM_THREADS="1")
    math=dep/".lake/packages/mathlib/.lake/build/lib/lean"
    def monitor():
        while True:
            try:
                mem=P("/sys/fs/cgroup/memory.current")
                rec=dict(t=time.time(),free=shutil.disk_usage(work).free,
                         memory=int(mem.read_text()) if mem.is_file() else None,
                         rss=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
                with (receipts/"stats.jsonl").open("a") as f:f.write(json.dumps(rec)+"\n")
            except OSError:
                pass
            time.sleep(30)
    threading.Thread(target=monitor,daemon=True).start()
    # Exact project build policy from C driver.py. Preserve heavy closure and
    # regenerate setup paths from fresh Mathlib artifacts, not historical objects.
    heavy=set()
    for n in order:
        if n in ("L18A25Assembly","L18A28Historical") or heavy.intersection(m[n]):heavy.add(n)
    require("SHEOriginal" in heavy,"Heavy proof closure missing")
    def build(n, check_root=None):
        root=src if check_root is None else check_root
        leaf=n.replace(".","/")
        file=root/(leaf+".lean"); o=obj/(leaf+".olean")
        o.parent.mkdir(exist_ok=True,parents=True)
        rec=log/(n+".json")
        lg=log/(n+".log")
        st=setup/(n+".json")
        siblings=[p for p in o.parent.glob(o.stem+".*") if p.name.endswith(
                  (".olean",".olean.server",".olean.private",".ilean",".ir",".ir.sig"))]
        if rec.exists():
            require(q.resume,"Unexpected completed module in new run")
            info=json.loads(rec.read_bytes())
            require(info["exit"]==0 and sha(file)==info["src"] and o.is_file() and
                    sha(o)==info["obj"] and lg.is_file() and sha(lg)==info["log"] and
                    info["artifacts"]=={p.relative_to(obj).as_posix():sha(p) for p in siblings},
                    f"Invalid resumed module receipt: {n}")
            return
        archive([*siblings,lg,st,log/(n+".failed.json")])
        t=time.time();use=check_root is not None or n in heavy
        cmd=[str(lean),"-j1","-R",str(root),"-DmaxHeartbeats=4000000"]
        if use:
            st=setup/(n+".json")
            subprocess.run([py,str(v/"portable/regenerate.py"),n,str(math),str(st)],check=True)
            cmd=[py,str(v/"portable/small_read.py"),"8192"]+cmd+["--setup="+str(st)]
        cmd+=["-o",str(o),str(file)]
        lg=log/(n+".log")
        with lg.open("xb") as f:
            rc=subprocess.run(cmd,cwd=root,env=env,stdout=f,stderr=subprocess.STDOUT).returncode
        info=dict(cmd=cmd,exit=rc,elapsed=time.time()-t,start=t,src=sha(file),
                  obj=sha(o) if o.exists() else None,log=sha(lg))
        if rc:
            jsonout(log/(n+".failed.json"),info)
            raise RuntimeError(n,lg.read_text(errors="replace")[-900:])
        info["artifacts"]={p.relative_to(obj).as_posix():sha(p) for p in
            o.parent.glob(o.stem+".*") if p.name.endswith(
              (".olean",".olean.server",".olean.private",".ilean",".ir",".ir.sig"))}
        require(o.is_file(),"Successful Lean command did not emit expected object")
        tmp=attempt_dir/(n+".receipt.tmp")
        jsonout(tmp,info)
        os.replace(tmp,rec)
    print("project start",len(m),len(heavy),flush=True)
    project_start=time.time()
    ts=graphlib.TopologicalSorter(m);ts.prepare()
    pending={};ready=[];count=0
    with cf.ThreadPoolExecutor(q.jobs) as ex:
        while ts.is_active():
            ready.extend(ts.get_ready())
            # Conservative weighted admission: Full16 class verified ~50 GiB peak,
            # reserve 64 GiB each; other very large files reserve 24 GiB. All
            # remaining unknown modules reserve 6 GiB. Keep >=80 GiB headroom.
            def weight(n):
                if n=="Full16" or re.match(r"^Unified\.Joint104\.Full[0-9]+At[0-9]+",n) or n in heavy:return 64
                size=locked["files"][g["modules"][n]["file"]]["bytes"]
                return 24 if size>=1_000_000 else 6
            active=sum(weight(n) for n in pending.values())
            expensive=sum(weight(n)==64 for n in pending.values())
            i=len(ready)-1
            while i>=0 and len(pending)<q.jobs:
                n=ready[i];w=weight(n)
                if active+w<=q.memory_budget_gib and (w<64 or expensive<3):
                    ready.pop(i);pending[ex.submit(build,n)]=n
                    active+=w;expensive+=int(w==64)
                i-=1
            require(bool(pending),"Project graph cannot advance under memory budget")
            done,_=cf.wait(pending,return_when=cf.FIRST_COMPLETED)
            for task in done:
                n=pending.pop(task);task.result();ts.done(n);count+=1
                if count%50==0 or n in heavy:
                    print(time.time(),count,n,shutil.disk_usage(work).free,flush=True)
    require(count==len(m),"Incomplete project graph")
    project_seconds=time.time()-project_start
    audit_start=time.time()
    build("VerifyOriginalV2",v/"checks")
    # Same 27 complete identities and axioms as in the actual independent C audit.
    live={k:x.split(", ") for k,x in re.findall(
          r"'([^']+)' depends on axioms: \[([^\]]+)\]",
          (log/"VerifyOriginalV2.log").read_text())}
    require(live==expected and len(live)==27 and all(set(x)==AXIOMS for x in live.values()),
            "The exact 27 axiom records differ from frozen expectations")
    build("FullKernelAxioms",v/"all-axioms")
    require("V23PASS 17462 568724" in (log/"FullKernelAxioms.log").read_text(),
            "Full declaration/axiom audit did not match 17462 modules and 568724 unique declarations")
    cmd=[py,str(v/"portable/small_read.py"),"8192",str(lean),"-j1","--run",
         "FinalKernel.lean","order.txt"]
    archive([log/"FinalKernel.log"])
    with (log/"FinalKernel.log").open("xb") as f:
        subprocess.run(cmd,cwd=v/"kernel",env=env,stdout=f,stderr=subprocess.STDOUT,check=True)
    k=(log/"FinalKernel.log").read_text()
    require("Kernel replay passed for 12 modules" in k and "unsafe or partial 0" in k and
            set(re.findall(r"^KERNEL (\S+)",k,re.M))==set(expected),
            "Exact final kernel replay did not match")
    verify_source(src)
    # Hash the actual generated proof records and main objects. Never import
    # the historical object digests, and never copy a private prior build.
    objects={}
    for f in obj.rglob("*"):
        if f.is_file():objects[f.relative_to(obj).as_posix()]={"sha256":sha(f),"bytes":f.stat().st_size}
    archive([receipts/"fresh-project-objects.json"])
    jsonout(receipts/"fresh-project-objects.json",objects)
    result=dict(status="PASS",origin_frozen_commit=ORIGIN,source_lock_SHA256=SOURCE_LOCK_SHA,
                leanSHA256=LEAN_SHA,proof_modules=count,axiom_results=live,
                audited_unique_declarations=568724,kernel_replay_modules=12,
                rootObjectSHA256=sha(obj/"SHEOriginal.olean"),
                project_object_manifestSHA256=sha(receipts/"fresh-project-objects.json"),
                axiom_logSHA256=sha(log/"VerifyOriginalV2.log"),
                full_audit_logSHA256=sha(log/"FullKernelAxioms.log"),
                kernel_logSHA256=sha(log/"FinalKernel.log"),
                seconds=dict(dependency=dep_seconds,project=project_seconds,
                             audits=time.time()-audit_start),
                max_child_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    result["dependency_manifestSHA256"]=sha(dep_manifest)
    result["cold_run_identitySHA256"]=sha(state)
    temp=attempt_dir/"result.completed.json"
    jsonout(temp,result)
    os.replace(temp,receipts/"result.json")
    print("COLD PASS",result["rootObjectSHA256"],flush=True)

if __name__=="__main__":
    main()
