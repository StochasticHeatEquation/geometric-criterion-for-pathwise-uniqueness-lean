"""Windows GitHub Actions controller; private SSH settings are provisioned on the runner."""
import hashlib, json, os, pathlib, re, shlex, subprocess, sys, tarfile, time
P=pathlib.Path
HERE=P(__file__).resolve().parent
LOCK="1388ef68804bdc1a3fd84d2e4770c26603f00e007336944049af145bde297b73"
DRIVER="9fe5a9fc3306682f589ed60426223edf44ee11e998ac70a3971137c568553945"
ROOT="1e5182cec732c1feb29340efb0dd3844d1c6ca38a83763c673708b6ff98590a6"
ORIGIN="018e57cc784c471c29e8b07936ead99458107ad9"
LEAN="d42bdbe506509e88ecadfef183c0df6f55ddb4dd0c7a9933cb224000c0688490"
def req(ok,msg):
    if not ok:raise RuntimeError(msg)
def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def git(*a):
    return subprocess.check_output(['git',*a],stderr=subprocess.PIPE)
def verify_checkout(commit):
    req(git('rev-parse','HEAD').decode().strip()==commit,'checkout commit mismatch')
    req(not git('status','--porcelain'),'checkout dirty')
    src=P('proof'); v=src/'verification'
    req(sha(v/'source-lock.json')==LOCK,'source-lock mismatch')
    lock=json.loads((v/'source-lock.json').read_bytes())
    tree={r.split(b'\t',1)[1].decode():r.split(b'\t',1)[0].split()[2].decode() for r in git('ls-tree','-r','-z','HEAD:proof').split(b'\0') if r}
    req(all(tree.get(k)==x['git_blob'] for k,x in lock['files'].items()),'locked Git blob mismatch')
    driver=v/'evidence/cold-20261231/runtime/mmap-resume.py'
    req(sha(driver)==DRIVER,'published offline driver mismatch')
    q=subprocess.run([sys.executable,str(driver),str(src),str(P(os.environ['EVIDENCE_DIR'])/'not-created'),'--source-only'],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    req(q.returncode==0 and b"SOURCE PASS 17462 " in q.stdout,"source-only check failed")
    print("SOURCE PASS 17462 "+LOCK,flush=True)
def binding():
    commit=os.environ['EXPECTED_COMMIT']; req(re.fullmatch('[0-9a-f]{40}',commit),'bad commit')
    req(os.environ['GITHUB_SHA']==commit and os.environ['GITHUB_REF']=='refs/heads/main','not explicit main commit')
    ident='she-ci-'+os.environ['GITHUB_RUN_ID']+'-'+os.environ['GITHUB_RUN_ATTEMPT']
    req(re.fullmatch(r'she-ci-\d+-\d+',ident),'bad run identity')
    return commit,ident
def ssh_call(action,commit,ident,output=None):
    # Runner-local SSH host alias, private key path and existing known_hosts.
    host=os.environ['SHE_HPC_SSH_HOST']; root=os.environ['SHE_HPC_ROOT_REL']
    key=P(os.environ['SHE_HPC_SSH_KEY']).expanduser()
    req(re.fullmatch(r'[A-Za-z0-9_.-]+',host) and re.fullmatch('[A-Za-z0-9_-]+',root),'invalid local runner settings')
    req(key.is_file(),'dedicated SSH key unavailable')
    # Use host alias for gateway account/port. Never print process command or stderr.
    code=(HERE/'remote.py').read_text(encoding='utf-8')
    cmd=' '.join(map(shlex.quote,['python3.11','-c',code,root,ident,action,commit]))
    args=['ssh','-i',str(key),'-o','BatchMode=yes','-o','IdentitiesOnly=yes','-o','StrictHostKeyChecking=yes',
        '-o','ConnectTimeout=20','-o','ServerAliveInterval=30','-o','ServerAliveCountMax=3',host,cmd]
    user=os.environ.get('SHE_HPC_SSH_USER'); port=os.environ.get('SHE_HPC_SSH_PORT','22')
    req(re.fullmatch(r'[0-9]{1,5}',port) and 1<=int(port)<=65535,'invalid SSH port')
    if user: req(re.fullmatch(r'[A-Za-z0-9_.@-]+',user),'invalid SSH user')
    args=args[:-2]+['-p',port]+(['-l',user] if user else [])+args[-2:]
    content=(HERE/'worker.py').read_bytes() if action=='submit' else b''
    try:
        if output:
            with output.open('xb') as out:
                proc=subprocess.run(args,input=content,stdout=out,stderr=subprocess.PIPE,timeout=5400)
        else:
            proc=subprocess.run(args,input=content,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=120)
    except (OSError,subprocess.TimeoutExpired):
        raise RuntimeError('HPC connection failed or timed out; check private runner diagnostics') from None
    req(proc.returncode==0,'HPC operation failed; inspect private runner/HPC diagnostics')
    if output:return
    return json.loads(proc.stdout)
def verify_evidence(archive,out,commit,job):
    out.mkdir()
    allowed={'result.json','run-binding.json','SHA256SUMS','VerifyOriginalV2.log','FullKernelAxioms.log',
             'FinalKernel.log','project-receipts.jsonl.gz','fresh-project-objects.json.gz','fresh-dependency-build-sha256.json.gz'}
    with tarfile.open(archive,'r:gz') as t:
        members=t.getmembers()
        req(len(members)==len(allowed) and {x.name for x in members}==allowed,'unexpected archive entries')
        for m in members:
            req(m.isfile() and 0<=m.size<=64*1024*1024,'unsafe archive')
            (out/m.name).write_bytes(t.extractfile(m).read())
    sums={n:h for h,n in (line.split('  ',1) for line in (out/'SHA256SUMS').read_text().splitlines())}
    req(set(sums)==allowed-{'SHA256SUMS'} and all(sha(out/n)==h for n,h in sums.items()),'archive digest mismatch')
    r=json.loads((out/'result.json').read_bytes()); b=json.loads((out/'run-binding.json').read_bytes())
    expected=json.loads(P('proof/verification/expected-axioms.json').read_bytes())
    req(b['commit']==commit and b['job_id']==job and b['fresh'] is True and b['resume'] is False
        and b['driver_sha256']==DRIVER and b['source_lock_sha256']==LOCK,'run binding mismatch')
    req(r['status']=='PASS' and r['origin_frozen_commit']==ORIGIN and r['source_lock_SHA256']==LOCK
        and r['leanSHA256']==LEAN and r['proof_modules']==17462 and r['axiom_results']==expected
        and len(expected)==27 and r['audited_unique_declarations']==568724 and r['kernel_replay_modules']==12
        and r['rootObjectSHA256']==ROOT,'complete exact PASS absent')
    for n,k in [('VerifyOriginalV2','axiom_logSHA256'),('FullKernelAxioms','full_audit_logSHA256'),('FinalKernel','kernel_logSHA256')]:
        req(sha(out/(n+'.log'))==r[k],'audit log hash mismatch')
    import gzip
    graph=json.loads(P('proof/verification/graph.json').read_bytes())['modules']
    with gzip.open(out/'fresh-project-objects.json.gz','rb') as f: objects=json.load(f)
    req(objects['SHEOriginal.olean']['sha256']==ROOT,'root object receipt mismatch')
    seen=set()
    with gzip.open(out/'project-receipts.jsonl.gz','rt',encoding='utf-8') as f:
        for line in f:
            a=json.loads(line); n=a['module']
            req(n in graph and n not in seen and a['exit']==0 and a['src']==graph[n]['sourceSHA256'],'invalid project receipt')
            obj=n.replace('.','/')+'.olean'
            req(a['obj']==objects[obj]['sha256'] and all(objects[k]['sha256']==h for k,h in a['artifacts'].items()),'module artifact receipt mismatch')
            seen.add(n)
    req(seen==set(graph) and len(seen)==17462,'incomplete project receipts')
    for n,k in [('fresh-project-objects.json','project_object_manifestSHA256'),('fresh-dependency-build-sha256.json','dependency_manifestSHA256')]:
        with gzip.open(out/(n+'.gz'),'rb') as f:
            req(hashlib.file_digest(f,'sha256').hexdigest()==r[k],'manifest mismatch')
def run():
    commit,ident=binding()
    req(os.environ['APPROVE_COMPUTE']=='true','explicit allocation approval absent')
    local=P(os.environ['EVIDENCE_DIR']);local.mkdir(parents=True,exist_ok=False)
    verify_checkout(commit)
    # One submission only; any failed/ambiguous response enters cancellation, never retries submit.
    try:
        s=ssh_call('submit',commit,ident)
        job=s.get('job_id'); req(job and job.isdigit(),'submission not confirmed')
        print('One HPC allocation submitted, waiting for terminal accounting',flush=True)
        start=time.monotonic(); queued=start
        while True:
            if time.monotonic()-start>18*3600:raise RuntimeError('HPC controller deadline')
            state=s['state']
            if state=='COMPLETED':
                req(s.get('exit')=='0:0' and s.get('seconds',0)<=16*3600,'Slurm exit or time mismatch')
                break
            if state in ('PENDING','CONFIGURING') and time.monotonic()-queued>90*60:
                raise RuntimeError('HPC queue exceeded 90 minutes')
            req(state in ('PENDING','CONFIGURING','RUNNING','COMPLETING','ACCOUNTING_PENDING','SUSPENDED'),'Slurm terminal failure')
            time.sleep(60)
            # Transient poll failure retries are bounded by overall deadline; no additional submit.
            for i in range(3):
                try:s=ssh_call('status',commit,ident);break
                except RuntimeError:
                    if i==2:raise
                    time.sleep(30)
        req(s.get('job_id')==job,'Slurm job identity changed')
        archive=local/'publish.tar.gz';ssh_call('fetch',commit,ident,archive)
        req(archive.stat().st_size<=64*1024*1024,'unexpectedly large evidence archive')
        verify_evidence(archive,local/'publish',commit,job)
        out=local/'publish'
        accounting=out/'controller-accounting.json'
        accounting.write_text(json.dumps({'github_commit':commit,'github_run_id':os.environ['GITHUB_RUN_ID'],'github_run_attempt':os.environ['GITHUB_RUN_ATTEMPT'],'slurm':s,'hpc_manifest_sha256':sha(out/'SHA256SUMS'),'result_sha256':sha(out/'result.json')},sort_keys=True)+'\n',encoding='utf-8')
        (out/'controller-accounting.sha256').write_text(sha(accounting)+'  controller-accounting.json\n',encoding='utf-8')
        req(git('rev-parse','HEAD').decode().strip()==commit and not git('status','--porcelain'),'checkout changed')
        with P(os.environ['GITHUB_STEP_SUMMARY']).open('a',encoding='utf-8') as f:
            f.write('## Full cold verification: PASS\n\n')
            f.write('Frozen commit: '+commit+'\n\n')
            f.write('Independent Slurm job completed 0:0; 17,462 modules; 27 exact checks; 568,724 declarations; 12 kernel replays.\n\n')
            f.write('Result SHA-256: '+sha(local/'publish/result.json')+'\n')
        print('COLD PASS '+ROOT)
    except BaseException:
        try:ssh_call('cancel',commit,ident)
        except Exception:pass
        raise
if __name__=='__main__':
    try:
        action=sys.argv[1]
        if action=='run':run()
        elif action=='cancel':
            commit,ident=binding(); print(ssh_call('cancel',commit,ident)['state'])
        else:raise RuntimeError('unknown controller action')
    except BaseException as e:
        # Avoid exception repr containing SSH command, private paths, or account names.
        print('HPC controller did not validate PASS; inspect private records.',file=sys.stderr)
        sys.exit(1)

