"""アナログ式マンデルブロ描画器の SPICE ネットリストを作り、ngspice で走らせる。 1 = 2.5 V, 1反復 = 20 us
使い方: python3 spice_mandel.py test | image N
"""
import os, subprocess, sys, time, numpy as np
from concurrent.futures import ThreadPoolExecutor
T=20e-6; N=32; U=2.5; P=(N+2)*T           # 1画素 = リセット1周期 + N反復 + 余り1周期
LIB=r"""
* AD633 の動作モデル: 差動乗算 + Z, 帯域 1 MHz, スルーレート 20 V/us, 出力上限 +-11 V, 出力オフセット
.subckt AD633 x1 x2 y1 y2 z w params: os=0 ge=0
Bp p 0 V = max(-11, min(11, (V(x1)-V(x2))*(V(y1)-V(y2))/10*(1+{ge}) + V(z) + {os}))
Bi 0 q I = 1n*20e6*tanh((V(p)-V(q))*6.283e6/20e6)
Cq q 0 1n
Eo w 0 q 0 1
Rz z 0 10meg
.ends
* LF398 の動作モデル: 保持容量 1 nF, 充電電流 5 mA まで, 保持時の飛び約 10 mV, 漏れ
.subckt SH in out ck params: os=0
Bi 0 h I = V(ck)>2.5 ? 5m*tanh((V(in)+{os}-V(h))/1.5) : 0
Ch h 0 1n
Cj ck h 2p
Rl h 0 50g
Eo out 0 h 0 1
.ends
* オペアンプ: 利得帯域 3 MHz, +-12 V まで
.subckt OPA p n o
Bg 0 a I = 1u*(V(p)-V(n))
Ra a 0 100g
Ca a 0 0.05305p
Bo o1 0 V = max(-12, min(12, V(a)))
Ro o1 o 50
.ends
"""
def pwl(name, vals):                        # 画素ごとに一定の電圧（1 us で切り替え）
    s=[f"0 {vals[0]:.6g}"]
    for i in range(1,len(vals)): s+= [f"{i*P:.9g} {vals[i-1]:.6g}", f"{i*P+1e-6:.9g} {vals[i]:.6g}"]
    return f"V{name} {name} 0 PWL(\n+ "+"\n+ ".join(s)+")"
def netlist(cs, out, ideal=False, fine=False):
    e=(lambda v:0) if ideal else (lambda v:v)
    n=len(cs); tot=n*P
    return f"""* analog mandelbrot
{LIB}
{pwl('a',[c.real*U for c in cs])}
{pwl('b',[c.imag*U for c in cs])}
Vc1 c1 0 PULSE(0 5 0.5u 50n 50n 9u {T})
Vc2 c2 0 PULSE(0 5 10.5u 50n 50n 9u {T})
Vrs rs 0 PULSE(5 0 {T*0.999} 50n 50n {P-T-2e-7} {P})
* 反転器 yn = -y
Xinv 0 inn yn OPA
Ri1 y inn 10k
Ri2 yn inn {10e3*(1+e(.01))}
Ci inn 0 5p
Cf yn inn 5p
* x' = (x-y)(x+y)+a   y' = x*2y+b   （W-Z間 1k, Z-加算入力間 3k で利得4）
Xm1 x y x yn z1 w1 AD633 os={e(.010)} ge={e(.005)}
R11 z1 a 3k
R12 w1 z1 1k
Xm2 x 0 y yn z2 w2 AD633 os={e(-.008)} ge={e(-.005)}
R21 z2 b 3k
R22 w2 z2 1k
* 1段目は phi1 で計算結果を取り込み、2段目は phi2 で次の値として出す（リセット中は 0 V）
Xs1 w1 mx c1 SH os={e(.003)}
Xs2 w2 my c1 SH os={e(-.002)}
Bx sx 0 V = V(rs)>2.5 ? 0 : V(mx)
By sy 0 V = V(rs)>2.5 ? 0 : V(my)
Xs3 sx x c2 SH os={e(-.002)}
Xs4 sy y c2 SH os={e(.003)}
* 比較器（|x|,|y| > 2 = 5 V）とラッチ
Bl 0 la I = V(rs)>2.5 ? -1m*V(la) : ((abs(V(x))>5.02 || abs(V(y))>5.02) && V(c2)<2.5 && V(la)<5 ? 5m : 0)
Cl la 0 1n
Rla la 0 100g
* 発散までの時間を溜める容量（輝度信号）
Bk 0 k I = V(rs)>2.5 ? -1m*V(k) : (V(la)<2.5 ? 10n/{T}*1e-3*20 : 0)
Ck k 0 200n
Rk k 0 100g
.options method=gear reltol=1e-3 abstol=1e-10 vntol=1e-5 {'' if fine else 'interp'}
.control
save x y la k w1 w2
tran {'0.2u' if fine else T} {tot} 0 1u
wrdata {out} v(x) v(y) v(la) v(w1)
quit
.endc
.end
"""
def run(cs, tag, **kw):
    open(tag+'.cir','w').write(netlist(cs, tag+'.dat', **kw))
    r=subprocess.run(['ngspice','-b',tag+'.cir'],capture_output=True,text=True)
    try: d=np.loadtxt(tag+'.dat')
    except Exception: print(r.stdout[-1500:], r.stderr[-1500:]); raise
    return d[:,0], d[:,1::2]
def math_orbit(c):
    z=0; o=[0]
    for _ in range(N): z=z*z+c; o.append(z)
    return np.array(o)
if __name__=='__main__' and sys.argv[1]=='test':
    cs=[0,-1,-0.122+0.745j,-0.5+0.5j,-1-1j,-2,0.3,1j]; t0=time.time()
    cs=[complex(c) for c in cs]
    for ideal in (True,False):
        t,d=run(cs,'t_ideal' if ideal else 't_real',ideal=ideal,fine=True)
        np.savez('test_%s.npz'%('ideal' if ideal else 'real'),t=t,d=d)
        print('誤差なし部品' if ideal else '誤差あり部品', '%.1fs'%(time.time()-t0), 'points',len(t))
        for i,c in enumerate(cs):
            ts=i*P+np.arange(1,N+2)*T-.2e-6; x=np.interp(ts,t,d[:,0])/U; y=np.interp(ts,t,d[:,1])/U; m=math_orbit(c)
            esc=[k for k in range(N+1) if max(abs(m[k].real),abs(m[k].imag))>2.008 or np.isnan(m[k])]; k=(esc[0] if esc else N+1)
            L=np.interp(ts+5e-6,t,d[:,2]); el=np.argmax(L>2.5) if (L>2.5).any() else None
            err=abs(x[:k]+1j*y[:k]-m[:k])
            print('  c=%-14s 数式の発散 %-5s SPICEの発散 %-5s 誤差 最初の5回 %.4f / 全体の最大 %.4f'%(c,esc[0] if esc else None,el,err[:5].max(),err.max()))
if __name__=='__main__' and sys.argv[1]=='image':
    M=int(sys.argv[2]); xs=np.linspace(-2.1,.7,M); ys=np.linspace(-1.4,1.4,M); t0=time.time()
    def row(j):
        t,d=run([complex(x,ys[j]) for x in xs],f'row{j}')
        L=d[:,2].reshape(-1); it=np.full(M,N)
        for i in range(M):
            q=np.arange(1,N+2)*T+i*P+.25*T; l=np.interp(q,t,L)>2.5
            if l.any(): it[i]=np.argmax(l)
        [os.path.exists(q) and os.remove(q) for q in (f'row{j}.cir',f'row{j}.dat')]; return it
    with ThreadPoolExecutor(2) as ex: I=np.array(list(ex.map(row,range(M))))
    np.save(f'img{M}.npy',I); print('image',M,'%.0fs'%(time.time()-t0))
    X,Y=np.meshgrid(xs,ys); c=X+1j*Y; z=0*c; ok=np.ones(c.shape,bool)
    for _ in range(N): z=np.where(ok,z*z+c,0); ok&=~((abs(z.real)>2.008)|(abs(z.imag)>2.008))
    print('SPICE と数式の内外の不一致: %d / %d 画素 (%.2f%%)'%(((I==N)!=ok).sum(),M*M,100*((I==N)!=ok).mean()))
