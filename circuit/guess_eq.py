"""数列 -> 方程式。SPICE 回路の電圧列 (x,y) と、つまみの値 a,b だけから、1歩の式を提案する。
部品候補の全組合せ（最大4項）を試し、記述長 = データのずれ + 式の長さ が最小のものを選ぶ（BIC）"""
import numpy as np, itertools
from spice_mandel import run, P, T, N, U
cs=[-.122+.745j,-.5+.5j,.3+0j,-1+.2j,.1+.6j,-.6-.4j,-1.2+.1j,.2-.5j]
t,d=run([complex(c) for c in cs],'guess',fine=True); S=[]
for i,c in enumerate(cs):
    ts=i*P+np.arange(1,N+2)*T-.2e-6; x=np.interp(ts,t,d[:,0])/U; y=np.interp(ts,t,d[:,1])/U
    for k in range(N):
        if max(abs(x[k]),abs(y[k]),abs(x[k+1]),abs(y[k+1]))>1.9: break
        S.append([x[k],y[k],c.real,c.imag,x[k+1],y[k+1]])
S=np.array(S); print('電圧の組',len(S))
def lib(q): x,y,a,b=q[:,:4].T; return dict([('1',x*0+1),('x',x),('y',y),('a',a),('b',b),('x*x',x*x),('x*y',x*y),('y*y',y*y),('x*x*x',x**3),('y*y*y',y**3),('x*x*y',x*x*y),('x*y*y',x*y*y),('a*x',a*x),('b*y',b*y)])
def guess(q,out):
    L=lib(q); n=len(q); null=n*np.log(np.mean((out-out.mean())**2)); best=(null+np.log(n),(),[])
    for m in range(1,5):
        for s in itertools.combinations(L,m):
            A=np.array([L[i] for i in s]).T; w,*_=np.linalg.lstsq(A,out,rcond=None); r=out-A@w
            b=n*np.log(np.mean(r*r)+1e-12)+m*(np.log(n)+2*np.log(len(L)))
            if b<best[0]: best=(b,s,w)
    return best,null
def show(nm,q,out):
    (b,s,w),null=guess(q,out); gain=null-b
    print(f"  {nm}' = "+(' '.join('%+.3f %s'%(v,i) for i,v in zip(s,w)) if s and gain>10 else '規則を提案しない'),'  縮んだ量 %.0f'%max(gain,0))
print('回路の列:'); show('x',S,S[:,4]); show('y',S,S[:,5])
r=np.random.default_rng(0); R=S.copy(); R[:,4:]=R[r.permutation(len(R)),4:]
print('順番をでたらめにした列:'); show('x',R,R[:,4]); show('y',R,R[:,5])
