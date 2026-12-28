"""cons の意味を変えて、S式からマンデルブロ集合を得る。出力: lisp_mandelbrot.png
  nil = 0,  cons(f,g) = f*g + c   よって x -> (x . x) は x -> x^2 + c
必要: numpy, matplotlib, 日本語フォント（下の font.family を手元のものに変更）
実行: python3 lisp_mandelbrot.py （数秒〜十数秒）
"""
import numpy as np, time
import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from matplotlib import font_manager; plt.rcParams['font.family'] = [f for f in ['Noto Sans CJK JP', 'Yu Gothic', 'Meiryo', 'Hiragino Sans', 'IPAexGothic', 'DejaVu Sans'] if f in {x.name for x in font_manager.fontManager.ttflist}][:1] or ['DejaVu Sans']
# T_0 = nil, T_{n+1} = cons(T_n,T_n) = T_n^2 + c の値と、c についての微分
def PT(n,c):
    p=np.zeros_like(c); d=np.zeros_like(c)
    for _ in range(n): d=2*p*d+1; p=p*p+c
    return p,d
# T_n の全零点（アーベルト法）。n=11 以上は発散したので 10 まで
def roots(n):
    N=2**(n-1); r=-.5+1.9*np.exp(2j*np.pi*(np.arange(N)+.37)/N)*1.0
    for it in range(3000):
        p,d=PT(n,r); w=np.where(p==0,0,p/d); D=r[:,None]-r[None]; np.fill_diagonal(D,1); s=(1/D).sum(1)-1
        st=w/(1-w*s); a=abs(st); st=np.where(a>.1,st/np.maximum(a,1e-300)*.1,st); r=r-st
        if abs(st).max()<1e-12: break
    p,d=PT(n,r); return r,it,abs(p/d).max()
t=time.time(); full=[]
for n in range(1,11):
    r,it,e=roots(n); full.append(r); print(n,len(r),it,e)
full=np.concatenate(full)
# 確認: 求めた零点がすべて M に属する（400回まで発散しない）
z=np.zeros_like(full); ok=np.ones(len(z),bool)
for _ in range(400): z=z*z+full; ok&=abs(z)<=2.0001; z[~ok]=0
print('centres staying bounded',ok.sum(),len(ok),time.time()-t)
# 新しい cons での全S式を、c の整数係数多項式として列挙（値が同じものは1つにまとめる）
S={(0,)}
def cons(f,g):
    v=np.convolve(np.array(f,object),np.array(g,object)); v=list(v)+[0]*(2-len(v)); v[1]+=1
    while len(v)>1 and v[-1]==0: v.pop()
    return tuple(v)
for d in range(1,7):
    l=[x for x in S if x!=(0,)]
    S=S|{(0,1)}|{cons(l[i],l[j]) for i in range(len(l)) for j in range(i,len(l))}; print(d,len(S),max(map(len,S))-1)
al=[]
for p in S:
    if len(p)>2: 
        q=np.array(p[1:],float); al.append(np.roots(q[::-1]))
al=np.concatenate(al); print('all-tree roots',len(al))
# 描画
E=[-2.1,.7,-1.4,1.4]; W=1000
X,Y=np.meshgrid(np.linspace(E[0],E[1],W),np.linspace(E[2],E[3],W)); c=X+1j*Y; z=0*c; esc=np.zeros(c.shape); live=np.ones(c.shape,bool)
for i in range(300):
    z[live]=z[live]**2+c[live]; o=live&(abs(z)>2); esc[o]=i+1; live&=~o
fig,ax=plt.subplots(1,3,figsize=(19,7),facecolor='#0b0d12')
for a,(r,ti) in zip(ax,[(None,'マンデルブロ集合 M（脱出時間）'),(full,'x → (x . x) を10回まで重ねた S式の零点'),(al,'新しい cons での全 S式（深さ6以下）の零点')]):
    a.set_facecolor('k'); a.set_title(ti,color='w',fontsize=14); a.tick_params(colors='#999')
    if r is None:
        a.imshow(np.where(live,0,np.log(esc+1)),origin='lower',extent=E,cmap='magma')
    else:
        a.contour(X,Y,live.astype(float),[.5],colors='#5b7fa8',linewidths=.5)
        a.plot(r.real,r.imag,',' if len(r)>9000 else '.',ms=2,color='#ffb066',alpha=.9)
    a.set_xlim(E[0],E[1]); a.set_ylim(E[2],E[3]); a.set_aspect('equal')
plt.tight_layout(); plt.savefig('lisp_mandelbrot.png',dpi=95,facecolor=fig.get_facecolor())
