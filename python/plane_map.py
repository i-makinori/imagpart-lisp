"""平面をまるごと写す。上: 場 Z(c) -> Z(c)^2 + c   下: 絵 g(z) -> g(z^2+c0)（絵の引き戻しだけ。画素の絵を補間で読み直す）"""
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from matplotlib.colors import hsv_to_rgb
from scipy.ndimage import map_coordinates
from matplotlib import font_manager; plt.rcParams['font.family'] = [f for f in ['Noto Sans CJK JP', 'Yu Gothic', 'Meiryo', 'Hiragino Sans', 'IPAexGothic', 'DejaVu Sans'] if f in {x.name for x in font_manager.fontManager.ttflist}][:1] or ['DejaVu Sans']
W=700; fig,ax=plt.subplots(2,5,figsize=(19,8.2),facecolor='#0b0d12')
X,Y=np.meshgrid(np.linspace(-2.1,.9,W),np.linspace(-1.5,1.5,W)); C=X+1j*Y; Z=0*C; S=[1,2,3,5,12]; k=0
for n in range(1,13):
    Z=Z*Z+C; m=abs(Z); Z=np.where(m>1e6,Z/m*1e6,Z)
    if n in S:
        im=hsv_to_rgb(np.dstack([(np.angle(Z)/2/np.pi)%1,np.full(m.shape,.75),np.where(m<=2,1,.28)])); a=ax[0,k]; a.imshow(im,origin='lower',extent=[-2.1,.9,-1.5,1.5]); a.set_title(f'場 Z(c)：{n} 回目',color='w',fontsize=14); k+=1
R=2.; g=np.linspace(-R,R,W); x,y=np.meshgrid(g,g); z=x+1j*y; c0=-.122+.745j; w=z*z+c0
px=lambda t:(t+R)/(2*R)*(W-1); grid=np.array([px(w.imag),px(w.real)]); img=(abs(z)<=2).astype(float); im0=img*(.45+.55*((np.floor(np.angle(z)/np.pi*6)+np.floor(abs(z)*4))%2)); k=0
for n in range(0,13):
    if n in [0,1,2,4,12]:
        a=ax[1,k]; a.imshow(im0,origin='lower',extent=[-R,R,-R,R],cmap='magma',vmin=0,vmax=1); a.set_title('絵 g(z)：'+('最初の円板' if n==0 else f'{n} 回写した後'),color='w',fontsize=14); k+=1
    im0=map_coordinates(im0,grid,order=1,cval=0)
for a in ax.flat: a.tick_params(colors='#777',labelsize=7)
plt.tight_layout(); plt.savefig('plane_map.png',dpi=72,facecolor=fig.get_facecolor())
