"""1セル = 1ビットの記憶。セル z の入力を、セル z^2+c の出力に配線するだけの回路。掛け算はしない"""
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from matplotlib import font_manager; plt.rcParams['font.family'] = [f for f in ['Noto Sans CJK JP', 'Yu Gothic', 'Meiryo', 'Hiragino Sans', 'IPAexGothic', 'DejaVu Sans'] if f in {x.name for x in font_manager.fontManager.ttflist}][:1] or ['DejaVu Sans']
def wired(n,c,R=1.6,steps=40):
    g=(np.arange(n)+.5)/n*2*R-R; X,Y=np.meshgrid(g,g); w=(X+1j*Y)**2+c
    i=np.floor((w.real+R)/(2*R)*n).astype(int); j=np.floor((w.imag+R)/(2*R)*n).astype(int)
    ok=(i>=0)&(i<n)&(j>=0)&(j<n); s=np.ones((n,n),int)
    for k in range(steps):
        t=np.where(ok,s[j.clip(0,n-1),i.clip(0,n-1)],0)
        if (t==s).all(): break
        s=t
    z=X+1j*Y; live=np.ones(z.shape,bool)
    for _ in range(200): z=np.where(live,z*z+c,9); live&=abs(z)<=2
    return s,k,(s!=live).mean(),ok.sum()
fig,ax=plt.subplots(2,4,figsize=(15,7.8),facecolor='#0b0d12')
for r,(c,nm) in enumerate([(-1+0j,'c = −1'),(-.122+.745j,'c = −0.122 + 0.745i')]):
    for a,n in zip(ax[r],[16,32,64,256]):
        s,k,e,w=wired(n,c); print(nm,n,'安定まで',k,'拍  点灯',s.sum(),' 配線',w,'本  真の集合との不一致 %.1f%%'%(100*e))
        a.imshow(s,origin='lower',cmap=matplotlib.colors.ListedColormap(['#160a0a','#ff5a3c'])); a.set_title(f'{nm}　{n}×{n}',color='w',fontsize=13); a.set_xticks([]); a.set_yticks([])
plt.tight_layout(); plt.savefig('wired_julia.png',dpi=75,facecolor=fig.get_facecolor())
# 光: 高さ h = Re(z^3)/3 の薄い面を通した光線の向きは grad h。これが conj(z^2) と一致するか
z=np.random.default_rng(0).normal(size=5)+1j*np.random.default_rng(1).normal(size=5); h=lambda z:(z**3).real/3; d=1e-5
print('grad h - conj(z^2) の最大', abs((h(z+d)-h(z-d))/(2*d)+1j*(h(z+1j*d)-h(z-1j*d))/(2*d)-np.conj(z**2)).max())
