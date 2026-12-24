"""One colouring (block_square.solve) for each class, under multiplication by units, of connected 4-sets of jumps of Z_m, m = 17, ..., 31.
Appends to quad_certs.jsonl and skips classes already there, so it can be stopped and run again.  usage: quad_certs.py SECONDS"""
import json,os,sys,time
from itertools import combinations
from concurrent.futures import ProcessPoolExecutor,as_completed
from block_square import reps,solve
F='quad_certs.jsonl'
def one(t):
    m,J=t
    for sec in (3,12):
        for a,b in combinations(J,2):
            r=solve(m,J,a,b,sec)
            if not isinstance(r,str): return dict(m=m,J=J,a=a,b=b,rows=r)
    return dict(m=m,J=J,fail=True)
if __name__=='__main__':
    t0=time.time(); lim=float(sys.argv[1]); done=set()
    if os.path.exists(F): done={(d['m'],tuple(d['J'])) for d in map(json.loads,open(F))}
    T=[(m,J) for m in range(17,32,2) for J in reps(m,4)]; todo=[t for t in T if t not in done]; bad=0
    ex=ProcessPoolExecutor(7); it=iter(todo); fs=set()
    with open(F,'a',newline='\n') as f:
        while True:
            while len(fs)<7 and time.time()-t0<lim:
                t=next(it,None)
                if t is None: break
                fs.add(ex.submit(one,t))
            if not fs: break
            x=next(as_completed(fs)); fs.remove(x); d=x.result()
            if 'fail' in d: bad+=1; print('no colouring found in time',d,flush=True)
            else: f.write(json.dumps(d)+'\n'); done.add((d['m'],tuple(d['J'])))
    print('classes',len(T),'done',len(done),'failed',bad)
