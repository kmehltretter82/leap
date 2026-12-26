# split-equal.py PROJECT WIDTH...: the middle edit from one starting state at one path, serial twice and with children: do artifacts and messages agree?
import json,os,re,shutil,subprocess,sys,time
R=os.environ['SPLIT_ROOT']; V=os.environ.get('V','split'); H=os.path.expanduser('~'); p=sys.argv[1]; root=f'{R}/{V}/{p}'
EDIT={'Clean':'Clean/Gadgets/Addition8/Theorems.lean','Strata':'Strata/Languages/Core/Logic/TraceInterpUsingDenote.lean','CompPoly':'CompPoly/Data/Classes/DCast.lean'}[p]
env=dict(ELAN_HOME=H+'/.elan',PATH=H+'/.elan/bin:/usr/bin:/bin',LANG='C.UTF-8',LAKE_NO_CACHE='1',HOME=f'{R}/{V}/home'); plan=f'{R}/{V}/{p}-edit-60.json'
leap=[f'{R}/bin-{V}/leap','build','-j',str(os.cpu_count()),'--offline',*os.environ.get('SPLIT_ARGS','').split()]
f=f'{root}/{EDIT}'; s=re.sub(r'\n(public )?theorem edit\d+ : True := trivial\n','',open(f).read()); pub='public ' if re.search('^module',s,re.M) else ''
N=time.time_ns()
def build(extra):
    q=subprocess.run(leap,cwd=root,env={**env,**extra},capture_output=True,text=True,timeout=1200); return q.returncode,q.stdout+q.stderr
open(f,'w').write(s+f'\n{pub}theorem edit{N}1 : True := trivial\n'); print('start',build({})[0],flush=True)
state=f'{root}/.lake/leap'; saved=f'{R}/{V}/{p}-state'; subprocess.run(['rm','-rf',saved]); subprocess.run(['cp','-a',state,saved],check=True); cache=f'{R}/{V}/home/.cache/leap'; csaved=f'{R}/{V}/{p}-cache'; subprocess.run(['rm','-rf',csaved]); subprocess.run(['cp','-a',cache,csaved],check=True)
open(f,'w').write(s+f'\n{pub}theorem edit{N}2 : True := trivial\n'); seen={}
clean=lambda t: '\n'.join(sorted(re.sub(r'\([\d.]+m?s\)|\[\d+/\d+\]','',l) for l in t.splitlines() if 'Built' not in l and 'Loading toolchain' not in l))
keep=f'{R}/equal'; subprocess.run(['rm','-rf',keep])
for w in ['serial',*sys.argv[2:]]:
    for a,b in ((state,saved),(cache,csaved)): subprocess.run(['rm','-rf',a]); subprocess.run(['cp','-a',b,a],check=True)
    c,o=build({'LEAP_TEST_PROOF_DEBUG':'1',**({'LEAP_TEST_PROOF_CHILDREN':plan,'LEAP_TEST_PROOF_WIDTH':w} if w.isdigit() else {})})
    rows={r['module']:r for r in map(json.loads,open(f'{state}/build/status.jsonl'))}; built=[m for m,r in rows.items() if r.get('artifact') and not r.get('cached')]
    logs=''.join(open(os.path.join(d,x),errors='replace').read()+'\n' for d,_,fs in os.walk(state+'/build/lanes') for x in fs if x.endswith('.log')); kids=len(re.findall('^split child',logs,re.M)); dec=len(re.findall('DECLINED',logs))
    seen[w]=({m:rows[m]['artifact'] for m in built},clean(o)); print(w,'exit',c,'built',len(built),'children',kids,'declined',dec,flush=True)
    os.makedirs(f'{keep}/{w}')
    for m in built:
        h=rows[m]['artifact']; src=[x for x in (f'{state}/artifacts/{h}',f'{state}/build/artifacts/{h}') if os.path.exists(x)] or subprocess.run(['find',state,cache,'-name',h+'*'],capture_output=True,text=True).stdout.split()
        src and shutil.copy(src[0],f'{keep}/{w}/{m}')
    open(f'{keep}/{w}.uses','w').write('\n'.join(l for l in logs.splitlines() if l.startswith(('use ','merge '))))
    open(f'{keep}/{w}.messages','w').write(clean(o)); print('  kept',len(os.listdir(f'{keep}/{w}')),flush=True)
    if w!='serial':
        a,b=seen['serial'][0],seen[w][0]; d=[m for m in a if a[m]!=b.get(m)]; print('  artifacts that differ from serial:',len(d),d,'| messages',('same' if seen['serial'][1]==seen[w][1] else 'DIFFER'),flush=True)
print('split-run-done')
