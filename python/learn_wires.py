"""ボタンを押す前後の絵だけから、1歩の規則 h' = W h（どのセルがどこを見ているか）を当てる"""
import numpy as np
n=32; R=1.6; c=-.122+.745j; r=np.random.default_rng(0)
g=(np.arange(n)+.5)/n*2*R-R; X,Y=np.meshgrid(g,g); w=(X+1j*Y)**2+c
i=np.floor((w.real+R)/(2*R)*n).astype(int); j=np.floor((w.imag+R)/(2*R)*n).astype(int)
ok=((i>=0)&(i<n)&(j>=0)&(j<n)).ravel(); src=np.where(ok,(j*n+i).ravel(),-1)
step=lambda s:np.where(ok,s[...,src],0)
def test(A):                       # A: 押す前の絵の束。前後の絵と矛盾しない行き先が1つだけ残ったセルを数える
    B=step(A); cand=np.vstack([A.T,np.zeros(len(A),int)]).astype(int); D=(cand@B)+((1-cand)@(1-B)); full=D==len(A)
    k=full.sum(0); true=np.where(ok,src,n*n); return ((k==1)&full[true,np.arange(n*n)]).mean()
s=np.ones(n*n,int); L=[]
for _ in range(20): L.append(s); s=step(s)
print('全点灯から20回押した記録: 規則が確定したセル %.1f%%'%(100*test(np.array(L))))
for m in [5,10,15,20,25,30]: print('でたらめな絵 %d枚で1回ずつ: %.1f%%'%(m,100*np.mean([test(r.integers(0,2,(m,n*n))) for _ in range(5)])))
