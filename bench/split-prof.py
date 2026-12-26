# split-prof.py PROJECT MODULE...: where the time of a module's own process goes, serial and with at most two children (perf, self time)
import collections,glob,json,os,re,subprocess,sys,time
R=os.environ['SPLIT_ROOT']; V='split'; H=os.path.expanduser('~'); p=sys.argv[1]; mods=sys.argv[2:]; root=f'{R}/{V}/{p}'
EDIT={'Clean':'Clean/Gadgets/Addition8/Theorems.lean','Strata':'Strata/Languages/Core/Logic/TraceInterpUsingDenote.lean'}[p]; f=f'{root}/{EDIT}'
env=dict(ELAN_HOME=H+'/.elan',PATH=H+'/.elan/bin:/usr/bin:/bin',LANG='C.UTF-8',LAKE_NO_CACHE='1',HOME=f'{R}/{V}/home',LEAP_TEST_PROOF_DEBUG='1'); plan=f'{R}/{V}/{p}-edit-60.json'
s=re.sub(r'\n(public )?theorem edit\d+ : True := trivial\n','',open(f).read()); pub='public ' if re.search('^module',s,re.M) else ''; T={}
for w in ('0','0','2'):
    open(f,'w').write(s+f'\n{pub}theorem edit{time.time_ns()} : True := trivial\n'); d='/tmp/split.data'; x={'LEAP_TEST_PROOF_CHILDREN':plan,'LEAP_TEST_PROOF_WIDTH':w} if w!='0' else {}
    q=subprocess.run(['sudo','-n','-E','perf','record','-q','-e','cpu-clock','-F','1999','-g','-o',d,'sudo','-n','-E','-u',os.environ.get('USER') or subprocess.check_output(['id','-un'],text=True).strip(),'env',*[f'{k}={v}' for k,v in {**env,**x}.items()],f'{R}/bin-{V}/leap','build','-j',str(os.cpu_count()),'--offline','--no-olean'],cwd=root,capture_output=True,text=True,timeout=900)
    log=''.join(open(g,errors='replace').read()+'\n' for g in glob.glob(f'{root}/.lake/leap/build/lanes/*.log')); pids={m:int(n) for m,n in re.findall(r'^split pid (\S+) (\d+)',log,re.M)}; print(w,'exit',q.returncode,q.stderr[-200:] if q.returncode else '',{m:pids.get(m) for m in mods},flush=True)
    self_=collections.defaultdict(collections.Counter); incl=collections.defaultdict(collections.Counter); want={pids.get(m):m for m in mods}
    cur=None; stack=[]
    def flush():
        if cur in want and stack:
            self_[want[cur]][stack[0]]+=1
            for n in set(stack): incl[want[cur]][n]+=1
    for l in subprocess.Popen(['sudo','-n','perf','script','-i',d,'--no-inline','-F','pid,ip,sym'],stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,text=True).stdout:
        if not l.strip(): flush(); stack=[]; continue
        if re.match(r'\s*\d+\s*$',l): cur=int(l); stack=[]; continue
        stack.append(re.sub(r'\+0x.*|::h[0-9a-f]{16}|\.llvm\.\d+','',l.strip().split(' ',1)[-1])[:110])
    flush(); T[w]=(self_,incl)
for m in mods:
    for k,name in ((0,'self'),(1,'with callees')):
        a,b=T['0'][k][m],T['2'][k][m]; print(f'== {m} {name}: ms serial {sum(T["0"][0][m].values())/1.999:.0f}, owner with 2 children {sum(T["2"][0][m].values())/1.999:.0f}')
        for n in sorted(set(a)|set(b),key=lambda n:a[n]-b[n])[:28 if k==0 else 45]: print(f'{a[n]/1.999:7.0f} -> {b[n]/1.999:7.0f}  {n}')
print('split-prof-done')
