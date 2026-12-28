"""アナログ式マンデルブロ描画器の模擬。1 = 2.5 V。乗算器 W = G*(X1-X2)(Y1-Y2)/10 + S,  G = 4"""
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from matplotlib import font_manager; plt.rcParams['font.family'] = [f for f in ['Noto Sans CJK JP', 'Yu Gothic', 'Meiryo', 'Hiragino Sans', 'IPAexGothic', 'DejaVu Sans'] if f in {x.name for x in font_manager.fontManager.ttflist}][:1] or ['DejaVu Sans']
U=2.5; N=32; W=256
def draw(gerr=0,off=0,noise=0,seed=1):
    r=np.random.default_rng(seed); g=1+gerr*r.uniform(-1,1,3); o=off*r.uniform(-1,1,4)
    X,Y=np.meshgrid(np.linspace(-2.1,.7,W),np.linspace(-1.4,1.4,W)); a,b=U*X,U*Y
    x=np.zeros_like(a); y=x.copy(); n=np.full(a.shape,N); live=np.ones(a.shape,bool); clip=lambda v:np.clip(v,-11,11)
    for i in range(N):
        ny=clip(-g[2]*y+o[0])                                   # 反転器 -y
        x1=clip(4*g[0]*((x-y+o[1])*(x-ny))/10+a+o[2])           # (x-y)(x+y)+a
        y1=clip(4*g[1]*(x*(y-ny+o[1]))/10+b+o[3])               # x*(2y)+b
        x=x1+noise*r.standard_normal(a.shape); y=y1+noise*r.standard_normal(a.shape)   # サンプルホールド2段
        out=live&((abs(x)>2*U)|(abs(y)>2*U)); n[out]=i+1; live&=~out
    return n,live
# 理想の数式と一致するか
X,Y=np.meshgrid(np.linspace(-2.1,.7,W),np.linspace(-1.4,1.4,W)); c=X+1j*Y; z=0*c; ok=np.ones(c.shape,bool)
for _ in range(N):
    z=np.where(ok,z*z+c,0); ok&=~((abs(z.real)>2)|(abs(z.imag)>2))
n0,l0=draw(); print('誤差なし: 数式との不一致画素', (l0!=ok).sum())
R=[('理想の部品',(0,0,0)),('誤差1%・ずれ10mV・雑音3mV',(.01,.01,.003)),('誤差3%・ずれ40mV・雑音15mV',(.03,.04,.015))]
fig,ax=plt.subplots(1,3,figsize=(17,6),facecolor='#0b0d12')
for A,(t,p) in zip(ax,R):
    n,l=draw(*p); print(t,'理想との内外の不一致 %.2f%%'%(100*(l!=l0).mean()))
    A.imshow(np.where(l,1,.55*(n/N)**.5),origin='lower',extent=[-2.1,.7,-1.4,1.4],cmap=matplotlib.colors.LinearSegmentedColormap.from_list('p',['#021006','#0f7a3a','#d8ffe0'])); A.set_title(t,color='w',fontsize=14); A.tick_params(colors='#999')
plt.tight_layout(); plt.savefig('analog_mandelbrot.png',dpi=85,facecolor=fig.get_facecolor())
