"""Fresh compute-node entry point; never uses existing work or receipts."""
import gzip, hashlib, json, os, pathlib, re, subprocess, sys, tarfile, shutil
P=pathlib.Path
DRIVER="9fe5a9fc3306682f589ed60426223edf44ee11e998ac70a3971137c568553945"
LOCK="1388ef68804bdc1a3fd84d2e4770c26603f00e007336944049af145bde297b73"
ROOT="1e5182cec732c1feb29340efb0dd3844d1c6ca38a83763c673708b6ff98590a6"
LEAN="d42bdbe506509e88ecadfef183c0df6f55ddb4dd0c7a9933cb224000c0688490"
ORIGIN="018e57cc784c471c29e8b07936ead99458107ad9"
def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def req(ok):
    if not ok:raise RuntimeError("cold verification invariant failed; inspect private HPC logs")
def main():
    base,run=map(P,sys.argv[1:3]); commit=sys.argv[3]
    req(re.fullmatch('[0-9a-f]{40}',commit))
    req(int(os.environ.get('SLURM_CPUS_PER_TASK','0'))>=96)
    req(int(os.environ.get('SLURM_MEM_PER_NODE','0'))>=327680)
    job=os.environ['SLURM_JOB_ID']; req(job.isdigit())
    req(shutil.disk_usage(run).free>=100*2**30)
    src=base/'source'; deps=base/'deps'; lean=base/'lean-4.37.0-linux/bin/lean'
    driver=base/'recovery-mmap-v4/cold-offline-mmap.py'
    req(driver.is_file() and sha(driver)==DRIVER)
    work=run/'work'; receipts=run/'receipts'
    req(not work.exists() and not receipts.exists())
    env={k:v for k,v in os.environ.items() if k.startswith('SLURM_') or k in ('HOME','USER','LOGNAME','LANG','LC_ALL','TMPDIR','PATH','LD_LIBRARY_PATH')}
    env['PATH']=str(base/'python311/bin')+os.pathsep+env.get('PATH','/usr/bin:/bin')
    with (run/'build.log').open('xb') as log:
        subprocess.run([sys.executable,str(driver),str(src),str(work),'--receipts',str(receipts),
            '--lean',str(lean),'--offline-packages',str(deps),'--jobs','40','--memory-budget-gib','192'],
            stdout=log,stderr=subprocess.STDOUT,env=env,check=True)
    r=json.loads((receipts/'result.json').read_bytes())
    expected=json.loads((src/'verification/expected-axioms.json').read_bytes())
    req(r['status']=='PASS' and r['origin_frozen_commit']==ORIGIN and r['source_lock_SHA256']==LOCK
        and r['leanSHA256']==LEAN and r['proof_modules']==17462 and r['axiom_results']==expected
        and len(expected)==27 and r['audited_unique_declarations']==568724 and r['kernel_replay_modules']==12
        and r['rootObjectSHA256']==ROOT)
    req(sha(work/'obj/SHEOriginal.olean')==ROOT)
    req(sha(receipts/'fresh-project-objects.json')==r['project_object_manifestSHA256'])
    req(sha(receipts/'fresh-dependency-build-sha256.json')==r['dependency_manifestSHA256'])
    req(sha(work/'cold-run.json')==r['cold_run_identitySHA256'])
    lock=json.loads((src/'verification/source-lock.json').read_bytes())
    graph=json.loads((src/'verification/graph.json').read_bytes())['modules']
    logs=receipts/'module-logs'
    pub=run/'publish'; pub.mkdir(mode=0o700)
    # Only allowlisted records leave the HPC; raw per-module logs remain private.
    # No raw cmd/cwd paths, account identity, or hostname in public receipts.
    objects=json.loads((receipts/'fresh-project-objects.json').read_bytes())
    with gzip.open(pub/'project-receipts.jsonl.gz','xt',encoding='utf-8') as f:
        for n in sorted(graph):
            v=json.loads((logs/(n+'.json')).read_bytes())
            req(v['exit']==0 and v['src']==graph[n]['sourceSHA256']==lock['files'][graph[n]['file']]['sha256'])
            req(v['log']==sha(logs/(n+'.log')))
            obj=n.replace('.','/')+'.olean'
            req(v['obj']==objects[obj]['sha256'])
            req(all(objects[k]['sha256']==h for k,h in v['artifacts'].items()))
            clean={k:v[k] for k in ('exit','elapsed','src','obj','log','artifacts')}
            clean['module']=n
            f.write(json.dumps(clean,sort_keys=True,separators=(',',':'))+'\n')
    for n,k in [('VerifyOriginalV2','axiom_logSHA256'),('FullKernelAxioms','full_audit_logSHA256'),('FinalKernel','kernel_logSHA256')]:
        data=(logs/(n+'.log')).read_bytes()
        req(hashlib.sha256(data).hexdigest()==r[k])
        # Authentic audit logs must be unmodified and not contain private route/path identifiers.
        req(not re.search(rb'(?i)(/publicfs\d*/|/home/|/root/|[A-Z]:\\Users|ssh://|PRIVATE KEY-----|github_pat_|gh[pousr]_[a-z0-9]{30,})',data))
        (pub/(n+'.log')).write_bytes(data)
    for n in ('fresh-project-objects.json','fresh-dependency-build-sha256.json'):
        with (receipts/n).open('rb') as f,gzip.open(pub/(n+'.gz'),'wb') as out:shutil.copyfileobj(f,out)
    shutil.copyfile(receipts/'result.json',pub/'result.json')
    (pub/'run-binding.json').write_text(json.dumps({'commit':commit,'job_id':job,'driver_sha256':DRIVER,
        'source_lock_sha256':LOCK,'fresh':True,'resume':False,'cpus':96,'memory_gib':320},sort_keys=True)+'\n')
    (pub/'SHA256SUMS').write_text(''.join(sha(x)+'  '+x.name+'\n' for x in sorted(pub.iterdir())))
    with tarfile.open(run/'publish.tar.gz','x:gz',compresslevel=3) as t:
        for f in sorted(pub.iterdir()):t.add(f,arcname=f.name,recursive=False)
if __name__=='__main__': main()


