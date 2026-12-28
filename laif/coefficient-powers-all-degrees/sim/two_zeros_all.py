# runs two_zeros.py on all pairs of the given degrees, <55 s per call, resumable
import subprocess,sys,time,json,os
t0=time.time(); P1={9:2.2442,10:2.5077,11:2.7363}
for n in map(int,sys.argv[1:]):
    for k in range(2,n//2+1):
        fn=f'two_{n-k}_{k}.json'
        while not(os.path.exists(fn) and not json.load(open(fn))['st']):
            left=54-(time.time()-t0)
            if left<8: print('time'); sys.exit()
            o=subprocess.run([sys.executable,'two_zeros.py',str(n-k),str(k),str(P1.get(n,3.0)),str(left-6)],capture_output=True,text=True); print(o.stdout.strip(),o.stderr[-300:],flush=True)
            if o.returncode: sys.exit(1)
print('ALL DONE',sys.argv[1:])
