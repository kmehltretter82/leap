# split-commands.py PROJECT: where the serial build of a middle edit spends its modules' time: theorem proofs, linters, and the other commands by their first line
import collections,json,os,re,subprocess,time
import sys
R=os.environ['SPLIT_ROOT']; V='split'; H=os.path.expanduser('~'); p=sys.argv[1]; root=f'{R}/{V}/{p}'
EDIT={'Clean':'Clean/Gadgets/Addition8/Theorems.lean','Strata':'Strata/Languages/Core/Logic/TraceInterpUsingDenote.lean','CompPoly':'CompPoly/Data/Classes/DCast.lean'}[p]; f=f'{root}/{EDIT}'
env=dict(ELAN_HOME=H+'/.elan',PATH=H+'/.elan/bin:/usr/bin:/bin',LANG='C.UTF-8',LAKE_NO_CACHE='1',HOME=f'{R}/{V}/home'); rec=f'{R}/{V}/{p}-commands.rec'
for x in ({},{'LEAP_TEST_PROOF_RECORD':rec}):
    s=re.sub(r'\n(public )?theorem edit\d+ : True := trivial\n','',open(f).read()); pub='public ' if re.search('^module',s,re.M) else ''
    if os.path.exists(rec): os.remove(rec)
    open(f,'w').write(s+f'\n{pub}theorem edit{time.time_ns()} : True := trivial\n'); q=subprocess.run([f'{R}/bin-{V}/leap','build','-j','8','--offline','--no-olean'],cwd=root,env={**env,**x},capture_output=True,text=True); print('exit',q.returncode,q.stderr[-300:] if q.returncode else '')
M=collections.defaultdict(lambda:[0,0,0,[],0])
for l in open(rec):
    m,n,t=l.rstrip('\n').split('\t'); t=float(t); e=M[m]
    if n=='*': e[0]=t
    elif n=='#lint': e[2]+=t
    elif n[0]=='#': e[3].append((t,int(n[1:]))); e[4]+=t
    else: e[1]+=t
print('all: thread %.1f s, theorem proofs %.1f, linters %.1f, commands with both %.1f'%tuple(sum(e[i] for e in M.values()) for i in (0,1,2,4)))
kinds=collections.Counter()
for m,e in M.items():
    src=open(f'{root}/{m.replace(".","/")}.lean').read().split('\n')
    def first(n):
        for l in src[n-1:n+12]:
            w=l.strip()
            if w and not w.startswith(('@[','--','/-','set_option','open ','omit','include','variable')): return w
        return src[n-1]
    e.append([(t,first(n)) for t,n in e[3]])
    for t,l in e[5]:
        w=[x for x in re.sub(r'@\[[^]]*\]','',l).split() if x not in ('private','public','protected','noncomputable','local','scoped','meta','@[expose]','unsafe','partial')]; kinds[w[0] if w else '?']+=t
print('commands by kind:',', '.join(f'{k} {t:.1f}' for k,t in kinds.most_common(14)))
for m in sorted(M,key=lambda m:-M[m][0])[:18]:
    e=M[m]; print(f'{m[-46:]:46} {e[0]:.2f} s: proofs {e[1]:.2f}, linters {e[2]:.2f}, before and after commands {e[0]-e[4]:.2f}')
    for t,l in sorted(e[5],reverse=True)[:5]: print(f'      {t:.2f}  {l[:110]}')
print('split-commands-done')
