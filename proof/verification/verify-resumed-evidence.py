"""Verify a frozen Lean cold-build evidence bundle, not a new Lean compilation."""
from pathlib import Path, PurePosixPath
import argparse, gzip, hashlib, json, re, subprocess, sys
P=Path
ORIGIN="018e57cc784c471c29e8b07936ead99458107ad9"
FROZEN="baadfe8c26ece14e67076276a9dbfc3574166aa7"
LOCK="1388ef68804bdc1a3fd84d2e4770c26603f00e007336944049af145bde297b73"
DRIVER="9fe5a9fc3306682f589ed60426223edf44ee11e998ac70a3971137c568553945"
LEAN="d42bdbe506509e88ecadfef183c0df6f55ddb4dd0c7a9933cb224000c0688490"
ROOT="1e5182cec732c1feb29340efb0dd3844d1c6ca38a83763c673708b6ff98590a6"
AUDITS={"VerifyOriginalV2.log":"axiom_logSHA256","FullKernelAxioms.log":"full_audit_logSHA256","FinalKernel.log":"kernel_logSHA256"}
AXIOMS={"propext","Classical.choice","Quot.sound"}
def need(ok,msg):
    if not ok: raise ValueError(msg)
def sha(p):
    with p.open("rb") as f: return hashlib.file_digest(f,"sha256").hexdigest()
def read(p): return json.loads(p.read_bytes())
def safe_name(s):
    x=PurePosixPath(s)
    return bool(s) and not x.is_absolute() and not any(y in ("",".","..") for y in x.parts) and "\\" not in s and ":" not in s and x.as_posix()==s
def manifest(bundle):
    lines=(bundle/"SHA256SUMS").read_text().splitlines()
    checks={}
    for line in lines:
        h,n=line.split("  ",1)
        need(re.fullmatch("[0-9a-f]{64}",h) and safe_name(n) and n!="SHA256SUMS" and n not in checks,"invalid checksum entry")
        p=bundle/n
        need(p.is_file() and not p.is_symlink() and p.resolve().is_relative_to(bundle.resolve()),"missing/unsafe evidence file")
        need(sha(p)==h,"evidence checksum mismatch: "+n)
        checks[n]=h
    all_files={p.relative_to(bundle).as_posix() for p in bundle.rglob("*") if p.is_file()}
    need(all_files==set(checks)|{"SHA256SUMS"},"evidence manifest not exhaustive")
    return checks
def source(repo):
    proof=repo/"proof"; v=proof/"verification"; lock=read(v/"source-lock.json")
    need(sha(v/"source-lock.json")==LOCK,"frozen source-lock digest mismatch")
    need(sha(v/"evidence/cold-20261231/runtime/mmap-resume.py")==DRIVER,"frozen driver digest mismatch")
    graph=read(v/"graph.json")["modules"]; expected=read(v/"expected-axioms.json")
    need(len(graph)==17462 and len(expected)==27 and all(set(x)==AXIOMS for x in expected.values()),"frozen graph/axioms mismatch")
    def tree(ref):
        raw=subprocess.check_output(["git","-C",str(repo),"ls-tree","-r","-z",ref+":proof"])
        return {row.split(b"\t",1)[1].decode():row.split(b"\t",1)[0].split()[2].decode() for row in raw.split(b"\0") if row}
    t0,t1=tree(FROZEN),tree("HEAD")
    need(len(lock["files"])==17468 and all(t0.get(n)==t1.get(n)==x["git_blob"] for n,x in lock["files"].items()),"locked Git blobs changed")
    for n,x in lock["files"].items():
        need(safe_name(n) and sha(proof/n)==x["sha256"],"source among locked files changed")
    need(all(graph[n]["sourceSHA256"]==lock["files"][graph[n]["file"]]["sha256"] for n in graph),"graph and source lock differ")
    return graph,expected
def evidence(bundle,graph,expected,mode):
    sums=manifest(bundle); r=read(bundle/"result.json")
    need(r["status"]=="PASS" and r["origin_frozen_commit"]==ORIGIN and r["source_lock_SHA256"]==LOCK and r["leanSHA256"]==LEAN and r["proof_modules"]==17462 and r["axiom_results"]==expected and r["audited_unique_declarations"]==568724 and r["kernel_replay_modules"]==12 and r["rootObjectSHA256"]==ROOT,"complete exact PASS absent")
    logs=bundle/"audits" if mode=="historical" else bundle
    for n,k in AUDITS.items():
        need(sha(logs/n)==r[k],"audit log digest mismatch")
    a=(logs/"VerifyOriginalV2.log").read_text(encoding="utf-8")
    found={n:[x.strip() for x in v.split(",")] for n,v in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]",a,re.M)}
    need(found==expected,"actual axiom log is not exact 27 declarations")
    full=(logs/"FullKernelAxioms.log").read_text(encoding="utf-8")
    need("V23PASS 17462 568724" in full,"full declaration audit not PASS")
    k=(logs/"FinalKernel.log").read_text(encoding="utf-8")
    need("Kernel replay passed for 12 modules" in k and "unsafe or partial 0" in k and set(re.findall(r"^KERNEL (\S+)",k,re.M))==set(expected),"kernel replay log is not exact PASS")
    for n,key in (("fresh-project-objects.json","project_object_manifestSHA256"),("fresh-dependency-build-sha256.json","dependency_manifestSHA256")):
        with gzip.open(bundle/(n+".gz"),"rb") as f:
            need(hashlib.file_digest(f,"sha256").hexdigest()==r[key],"manifest digest mismatch")
    with gzip.open(bundle/"fresh-project-objects.json.gz","rt",encoding="utf-8") as f: objects=json.load(f)
    need(objects["SHEOriginal.olean"]["sha256"]==ROOT,"root object mismatch")
    seen=set(); members=set()
    with gzip.open(bundle/"project-receipts.jsonl.gz","rt",encoding="utf-8") as f:
        for line in f:
            v=json.loads(line); n=v["module"]
            need(n in graph and n not in seen and v["exit"]==0 and v["src"]==graph[n]["sourceSHA256"],"missing/duplicate/incorrect module receipt")
            o=n.replace(".","/")+".olean"
            need(v["obj"]==objects[o]["sha256"] and v["artifacts"].get(o)==v["obj"] and all(safe_name(p) and objects[p]["sha256"]==h for p,h in v["artifacts"].items()),"project object/receipt mismatch")
            need(re.fullmatch("[0-9a-f]{64}",v["log"]),"invalid module log digest")
            seen.add(n);members.update(v["artifacts"])
    need(seen==set(graph) and len(seen)==17462,"incomplete project receipts")
    if mode=="resumed":
        b=read(bundle/"run-binding.json")
        need(b["commit"]==FROZEN and b["job_id"]=="7359312" and b["prior_github_run_id"]=="52994549821" and b["prior_job_id"]=="7355963" and b["prior_successful_modules"]==16107 and b["fresh"] is True and b["resume"] is True and b["driver_sha256"]==DRIVER and b["source_lock_sha256"]==LOCK,"resume provenance mismatch")
        # Preserve known terminal accounting as separate retrieved evidence, not an invented statement.
        a=read(bundle/"continuation-accounting.json")
        need(a["frozen_commit"]==FROZEN and a["prior_job"]["job_id"]=="7355963" and a["prior_job"]["state"]=="CANCELLED" and a["resume_job"]["job_id"]=="7359312" and a["resume_job"]["state"]=="COMPLETED" and a["resume_job"]["exit"]=="0:0" and a["result_sha256"]==sha(bundle/"result.json"),"continuation accounting not exact")
    print("EVIDENCE_CHECK_PASS",mode,17462,27,568724,12,ROOT,flush=True)
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("repo",type=P);p.add_argument("bundle",type=P);p.add_argument("--mode",choices=["historical","resumed"],required=True)
    a=p.parse_args();g,x=source(a.repo);evidence(a.bundle,g,x,a.mode)
if __name__=="__main__":main()
