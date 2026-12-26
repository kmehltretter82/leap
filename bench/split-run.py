# split-run.py CORES ROUNDS N,N.. PROJECT:WHAT...: one binary, one copy: an edit's rebuild with at most N children for a module (0: none), in turn, after two runs that are not timed
import json, os, re, statistics as st, subprocess, sys, time, glob
C=os.environ.get('SPLIT_ROOT','/home/leap/work/proof-pool/cold'); V=os.environ.get('V','split'); H=os.path.expanduser('~'); sys.argv[0]='x'; cores,rounds,ns=sys.argv[1],int(sys.argv[2]),sys.argv[3].split(',')
EDIT={'Clean':'Clean/Gadgets/Addition8/Theorems.lean','Strata':'Strata/Languages/Core/Logic/TraceInterpUsingDenote.lean','CompPoly':'CompPoly/Data/Classes/DCast.lean'}
SMALL={'Clean':'Clean/Examples/Add32Explicit.lean','Strata':'Strata/Languages/Core/Counterexample/RunTargetSound.lean','CompPoly':'CompPoly/Univariate/EvalFastFields.lean'}
if cores=='auto':
    allowed=sorted(os.sched_getaffinity(0)); assert len(allowed)==8,allowed; cores=','.join(map(str,allowed))
base=dict(ELAN_HOME=H+'/.elan',PATH=H+'/.elan/bin:/usr/local/bin:/usr/bin:/bin',LANG='C.UTF-8',LAKE_NO_CACHE='1',**({'LEAP_TEST_PROOF_DEBUG':'1'} if 'DEBUG' in os.environ else {}),HOME=f'{C}/{V}/home'); j=0
for part in cores.split(','): a,b=(part.split('-')*2)[:2]; j+=int(b)-int(a)+1
def run(p,what,extra):
    root=f'{C}/{V}/{p}'; f=f'{root}/{(EDIT if what=="edit" else SMALL)[p]}'; s=re.sub(r'\n(public )?theorem edit\d+ : True := trivial\n','',open(f).read()); open(f,'w').write(s+f'\n{"public " if re.search("^module",s,re.M) else ""}theorem edit{time.time_ns()} : True := trivial\n')
    t=time.monotonic(); q=subprocess.run(['taskset','-c',cores,f'{C}/bin-{V}/leap','build','-j',str(j),'--offline',*os.environ.get('SPLIT_ARGS','').split()],cwd=root,env={**base,**extra},capture_output=True,text=True); t=time.monotonic()-t
    log=q.stdout+q.stderr
    for g in glob.glob(f'{root}/.lake/leap/build/**/*.log',recursive=True): log+='\n'+open(g,errors='replace').read()
    if q.returncode: print(p,what,extra,'exit',q.returncode,(q.stdout+q.stderr)[-600:],flush=True)
    rows=[json.loads(l) for l in open(f'{root}/.lake/leap/build/status.jsonl')]; return t,sum(1 for r in rows if r.get('artifact') and not r.get('cached')),sorted(set(l for l in log.splitlines() if l.startswith(('split ','wait ','helper ','finish'))))
for x in sys.argv[4:]:
    p,what=x.split(':'); R={k:[] for k in ns}; last={}
    for _ in range(2): run(p,what,{'LEAP_TEST_PROOF_WIDTH':'0'})
    for i in range(rounds):
        for k in ns if i%2==0 else ns[::-1]: t,b,log=run(p,what,{'LEAP_TEST_PROOF_WIDTH':k}); R[k].append((t,b)); last[k]=log
    m={k:st.median(t for t,_ in v) for k,v in R.items()}
    for k,v in R.items(): print(f"{p:9}{what:6}{cores} at most {k}: {' '.join(f'{t:.2f}' for t,_ in v)} | median {m[k]:.2f} s ({100*(m[k]/m[ns[0]]-1):+.1f}%), built {sorted(set(b for _,b in v))}",flush=True)
    open(f'{C}/{V}/{p}-{what}.log','w').write('\n'.join(f'{k}: {l}' for k,v in last.items() for l in v)); L=last[ns[-1]]; print('\n'.join([l for l in L if not l.startswith('split child')][:40]+[l for l in L if 'FAILED' in l or 'kernel' in l or 'failed' in l][:20]),flush=True)
print('split-run-done')
