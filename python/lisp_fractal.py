"""S式を正則函数として表し、零点と値の射影を描く。出力: lisp_fractal.png
  nil = 0,  cons(f,g)(z) = 1 + z*( f(z^2) + z*g(z^2) )
必要: numpy, matplotlib, 日本語フォント（下の font.family を手元のものに変更）
実行: python3 lisp_fractal.py （約1分）
"""
import numpy as np, time
import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from matplotlib import font_manager; plt.rcParams['font.family'] = [f for f in ['Noto Sans CJK JP', 'Yu Gothic', 'Meiryo', 'Hiragino Sans', 'IPAexGothic', 'DejaVu Sans'] if f in {x.name for x in font_manager.fontManager.ttflist}][:1] or ['DejaVu Sans']
# 深さ5以下の全S式（アトムは nil のみ）の係数表。1行が1つのS式
C=np.zeros((1,1),np.uint8)
for d in range(1,6):
    n=len(C); m=C.shape[1]; L=2**d-1
    N=np.zeros((n*n+1,L),np.uint8); N[1:,0]=1
    if d>1:
        N[1:,1::2]=np.repeat(C,n,0); N[1:,2::2]=np.tile(C,(n,1))
    C=N; print(d,C.shape, 'distinct',len(np.unique(C,axis=0)))
# 確認: 番号 k のノードが cons なら、その親も cons である
def par(k):
    L=(k+1).bit_length()-1; lo=2**(L-1)
    return k-lo if k-lo<=2*lo-2 else k-2*lo
for k in range(1,C.shape[1]): assert (C[:,k]<=C[:,par(k)]).all()
# 確認: 偶部・奇部で car / cdr が取り出せる
P=lambda c,z:np.polyval(c[::-1].astype(float),z)
z=.3+.4j; h=C[123456]; kf=lambda z:(P(h,z)-1)/z
assert abs((kf(z)+kf(-z))/2-P(h[1::2],z*z))<1e-12 and abs((kf(z)-kf(-z))/(2*z)-P(h[2::2],z*z))<1e-12
# 零点: 次数ごとに同伴行列の固有値を求め、2次元ヒストグラムにする
t=time.time()
deg=C.shape[1]-1-np.argmax(C[:,::-1],1); B=1200; R=1.7
H=np.zeros((B,B)); cnt=0; mx=0
for g in range(1,C.shape[1]):
    X=C[(deg==g)&(C[:,0]==1),:g+1].astype(float)
    for i in range(0,len(X),20000):
        x=X[i:i+20000]; M=np.zeros((len(x),g,g)); 
        if g>1: M[:,np.arange(1,g),np.arange(g-1)]=1
        M[:,0,:]=-x[:,g-1::-1]
        r=np.linalg.eigvals(M).ravel(); cnt+=len(r); mx=max(mx,abs(r).max())
        a,_,_=np.histogram2d(r.imag,r.real,B,[[-R,R]]*2); H+=a
print('roots',cnt,'max|root|',mx,time.time()-t)
# 埋め込み E を k 回掛けたS式の、点 z での値。E(nil)=nil, E(x . y)=(E(x) E(y))
def V(k,d,z):
    if d==0: return np.zeros(1,complex)
    if k==0: a=V(0,d-1,z**2)*z; b=V(0,d-1,z**2)*z**2; s=1
    if k==1: a=V(1,d-1,z**2)*z; b=V(1,d-1,z**4)*z**4; s=1+z*z
    if k==2: a=V(2,d-1,z**2)*z; w=z**4; b=(1+w*w+w*V(2,d-1,w*w))*z**4; s=1+z*z
    return np.r_[0,(s+a[:,None]+b[None,:]).ravel()]
z0=.93*np.exp(1j*1.9)
fig,ax=plt.subplots(2,2,figsize=(13,13.6),facecolor='#0b0d12')
def show(a,H,ext,t):
    a.imshow(np.log1p(H),origin='lower',extent=ext,cmap='magma',interpolation='bilinear'); a.set_title(t,color='w',fontsize=13); a.set_facecolor('k'); a.tick_params(colors='#999',labelsize=8)
show(ax[0,0],H,[-R,R,-R,R],'全S式（深さ5以下）の多項式の零点')
for a,k in zip([ax[0,1],ax[1,0],ax[1,1]],range(3)):
    v=V(k,5,z0)[1:]; c=(v.real.max()+v.real.min())/2+1j*(v.imag.max()+v.imag.min())/2; r=max(np.ptp(v.real),np.ptp(v.imag))/2*1.05
    e=[c.real-r,c.real+r,c.imag-r,c.imag+r]
    h,_,_=np.histogram2d(v.imag,v.real,700,[e[2:],e[:2]]); show(a,h,e,['値の射影：埋め込みなし','値の射影：埋め込み E を1回','値の射影：埋め込み E を2回'][k]); print(k,len(v),len(np.unique(np.round(v,10))))
plt.tight_layout(); plt.savefig('lisp_fractal.png',dpi=110,facecolor=fig.get_facecolor())
