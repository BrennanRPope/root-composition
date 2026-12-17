"""Figure 62: the steepest path at p = a = 2, s = 2.41 (the worst s), traced, with the hand boxes that pin it.
Saved as a 256-colour PNG (the repo's figure rule)."""
import io, sys, warnings; warnings.simplefilter('ignore')
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
from PIL import Image
sys.path.insert(0,'.')
import gamma_bent_ray as br
from gamma_steep_path import setup, trace
from gamma_hand_total import trace_to_depth
from gamma_stretch import Jreal
def save_small(fig, path, **kw):
    buf = io.BytesIO(); fig.savefig(buf, format="png", **kw)
    Image.open(buf).convert("RGB").quantize(256).save(path, optimize=True)
p,s=2,2.41
q,lmh,Eg,us,K,d,h,hp=setup(p,s,0); a=q+1; L=abs((a+1j*s)/(1+1j*s)); D=min(p*np.pi/2,np.pi); sk=np.sqrt(K)
xs,ys=us.real,-us.imag; As=np.log(-np.expm1(-us))
fig,ax=plt.subplots(figsize=(6.4,4.6))
for back,col in ((True,'tab:blue'),(False,'tab:orange')):
  S,U,_=trace(us,d,K,hp,-1,lambda u:u.real<1e-7) if back else trace_to_depth(us,d,K,hp,D,s)
  jm=np.ones_like(S) if back else Jreal(S,q,L); ds=np.gradient(S); dl=np.cumsum(jm*ds)/sk
  idx=np.linspace(0,len(S)-1,10).astype(int)[1:]
  B=br.boxes(S[idx],dl[idx],xs,ys,As,q,s,back)
  for (xl,xh,yl,yh) in B:
    ax.add_patch(Rectangle((xl,yl),xh-xl,min(yh,np.pi)-yl,fill=False,ec=col,lw=0.8,alpha=0.7))
  ax.plot(U.real,-U.imag,color=col,lw=2,label='back leg (to u = 0, the near end)' if back else 'forward leg (to depth π)')
ax.axhline(D,color='gray',ls=':',lw=1); ax.text(0.05,D+0.04,'cut at depth π, then the flat leg',fontsize=8,color='gray')
ax.plot([xs],[ys],'ko',ms=4); ax.text(xs+0.05,ys-0.12,'saddle',fontsize=8)
t=np.linspace(0,4,50); ax.plot(xs+t/(1+s*s),ys+s*t/(1+s*s),'k--',lw=0.8,label='straight ray (q = 0)')
ax.set_xlabel('x = Re u'); ax.set_ylabel('depth y = −Im u'); ax.set_xlim(0,3); ax.set_ylim(0,3.4)
ax.set_title('Steepest path at p = a = 2, s = 2.41, pinned by hand boxes',fontsize=10); ax.legend(fontsize=8,loc='lower right')
save_small(fig,'figures/fig62-lee-yang-bent-ray-boxes.png',dpi=110,bbox_inches='tight')
