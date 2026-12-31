"""Remote control plane. Executed via authenticated SSH; no network on compute node."""
import base64, json, os, pathlib, re, shlex, subprocess, sys
P=pathlib.Path
os.umask(0o077)
base, ident, action, commit=sys.argv[1:5]
assert re.fullmatch(r'[a-zA-Z0-9_-]+',base)
assert re.fullmatch(r'she-ci-[0-9]+-[0-9]+',ident)
assert re.fullmatch(r'[a-f0-9]{40}',commit)
base=P.home()/base
run=base/'ci-runs'/ident
marker=run/'submission.json'
jobfile=run/'slurm-job-id'
name=ident
def call(args):
    return subprocess.check_output(args,stderr=subprocess.PIPE,text=True).strip()
def jobid():
    if jobfile.exists():
        j=jobfile.read_text().strip()
        assert re.fullmatch(r'[0-9]+',j)
        return j
    # An ambiguous or disconnected submission is never resubmitted.
    return None
def status():
    j=jobid()
    if not j:
        return {'state':'UNKNOWN' if marker.exists() else 'ABSENT'}
    q=subprocess.run(['squeue','-h','-j',j,'-o','%T'],stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True).stdout.strip()
    if q and q.splitlines()[0].strip() in ('PENDING','CONFIGURING','RUNNING','COMPLETING','SUSPENDED'):
        return {'state':q.splitlines()[0].strip(),'job_id':j}
    lines=call(['sacct','-X','-n','-P','-j',j,'--format=JobIDRaw,State,ExitCode,ElapsedRaw']).splitlines()
    rows=[r.split('|') for r in lines if r.split('|')[0]==j]
    if len(rows)!=1:
        return {'state':'ACCOUNTING_PENDING','job_id':j}
    r=rows[0]
    return {'state':r[1].split()[0].rstrip('+'),'exit':r[2],'seconds':int(r[3]),'job_id':j}
if action=='submit':
    assert base.is_dir() and (base/'source').is_dir() and (base/'deps').is_dir()
    if marker.exists():
        print(json.dumps(status()));sys.exit(0)
    run.mkdir(mode=0o700,parents=True,exist_ok=False)
    worker=run/'worker.py'
    worker.write_bytes(sys.stdin.buffer.read())
    assert worker.stat().st_size<100000
    marker.write_text(json.dumps({'commit':commit,'run':ident,'fresh':True})+'\n')
    # Named unique allocation; no retry after ambiguous failure.
    py=base/'python311/bin/python3'
    cmd=shlex.join([str(py),str(worker),str(base),str(run),commit])
    j=call(['sbatch','--parsable','--job-name='+name,'--partition=amd_9755-m8,amd_m8_768',
        '--nodes=1','--ntasks=1','--cpus-per-task=96','--mem=320G','--time=16:00:00',
        '--output='+str(run/'slurm.log'),'--error='+str(run/'slurm.log'),'--export=NONE',
        '--wrap='+cmd]).split(';')[0]
    assert re.fullmatch(r'[0-9]+',j)
    jobfile.write_text(j+'\n')
    print(json.dumps(status()))
elif action=='status':
    print(json.dumps(status()))
elif action=='cancel':
    j=jobid()
    if j and status()['state'] not in ('COMPLETED','FAILED','CANCELLED','TIMEOUT','OUT_OF_MEMORY','NODE_FAIL','PREEMPTED'):
        subprocess.run(['scancel',j],check=True,stdout=subprocess.DEVNULL,stderr=subprocess.PIPE)
    elif not j and marker.exists():
        # Reconcile ambiguous submission by *exact unique name*; never touch other jobs.
        ids=call(['squeue','-h','--name='+name,'-o','%i']).splitlines()
        for i in ids:
            assert re.fullmatch(r'[0-9]+',i)
            subprocess.run(['scancel',i],check=True,stdout=subprocess.DEVNULL,stderr=subprocess.PIPE)
    print(json.dumps({'state':'cancel-requested'}))
elif action=='fetch':
    s=status()
    assert s['state']=='COMPLETED' and s['exit']=='0:0'
    with (run/'publish.tar.gz').open('rb') as f:
        while True:
            b=f.read(1024*1024)
            if not b: break
            sys.stdout.buffer.write(b)
else:
    raise RuntimeError('unknown action')

