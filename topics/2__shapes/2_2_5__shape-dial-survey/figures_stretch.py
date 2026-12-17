"""Draws Figures 58 to 61 on page 2.2.5 (Fable, Dec 16 2026). Reads gamma_hand_total.json and gamma_true_distance.json."""
import numpy as np, json, sys, warnings, matplotlib
matplotlib.use('Agg'); import matplotlib.pyplot as plt
warnings.simplefilter('ignore'); sys.path.insert(0,'.')
from gamma_steep_path import setup, trace
from gamma_stretch import Jreal
B,O,A,Y='#257de0','#f47230','#00b894','#f2a600'; T1,T2,G='#191919','#666666','#d9d9d9'
plt.rcParams.update({'font.size':11,'axes.edgecolor':T2,'axes.labelcolor':T1,'xtick.color':T2,'ytick.color':T2,'axes.spines.top':False,'axes.spines.right':False,'axes.grid':True,'grid.color':'#eeeeee','lines.linewidth':2})
def legs(p,s,c=0,depth=np.pi):
    q,lmh,Eg,us,K,d,h,hp=setup(p,s,c); lam=(q+1+1j*s)/(1+1j*s); ws=1/lam
    out=[]
    for sign,stop in ((-1,lambda u:u.real<1e-7),(1,lambda u:u.imag<-depth)):
        S,U,J=trace(us,d,K,hp,sign,stop); w=np.exp(-U); out.append((S,U,J,(w-ws)/(1-w)))
    return q,lam,out
# ---- fig 1: the path in the v plane, the sector, the chord
fig,ax=plt.subplots(1,2,figsize=(12,5.4))
for k,(p,s) in enumerate(((2,1.0),(2,4.0))):
    q,lam,(bk,fw)=legs(p,s); al=-np.angle(lam); a_=ax[k]
    R=1.6
    th=np.linspace(al-np.pi/2,np.pi/2,60); a_.fill(np.r_[0,R*2*np.cos(th)],np.r_[0,R*2*np.sin(th)],color=B,alpha=0.08,lw=0)
    a_.plot(bk[3].real,bk[3].imag,color=B,label='back leg (to the near end, v = ∞)')
    a_.plot(fw[3].real,fw[3].imag,color=O,label='forward leg (to depth π)')
    i=int(len(fw[0])*0.55); vv=fw[3][i]; a_.plot([0,vv.real],[0,vv.imag],color=T2,lw=1.2,ls='--'); a_.plot([vv.real],[vv.imag],'o',color=O,ms=6,mec='white')
    a_.annotate('chord from the saddle',xy=(vv.real/2,vv.imag/2),xytext=(-0.95,0.55),color=T2,fontsize=10,arrowprops=dict(arrowstyle='-',color=T2,lw=0.8))
    for z,nm,dy in ((-1,'v = −1',0.09),(-1/lam,'v = −1/λ (far end)',-0.16)):
        a_.plot([z.real],[z.imag],'x',color=T1,ms=8,mew=2); a_.text(z.real-0.05,z.imag+dy,nm,color=T1,fontsize=10,ha='center')
    a_.plot([0],[0],'o',color=T1,ms=6); a_.text(0.04,-0.13,'saddle',color=T1,fontsize=10)
    a_.text(0.75,0.95,'sector: Re v ≥ 0\nand Re λv ≥ 0',color=B,fontsize=10)
    a_.set_xlim(-1.35,1.6); a_.set_ylim(-1.0,1.5); a_.set_aspect('equal'); a_.set_xlabel('Re v'); a_.set_ylabel('Im v')
    a_.set_title('p = a = %g, s = %g'%(p,s),color=T1,fontsize=12)
    if k==0: a_.legend(loc='lower right',frameon=False,fontsize=9.5)
fig.suptitle('The steepest path seen from the saddle. Back leg stays in the sector; forward leg heads for the far end',color=T1,fontsize=12.5)
fig.tight_layout(rect=(0,0.02,1,1)); fig.savefig('figures/fig58-lee-yang-stretch-sector.png',dpi=150); plt.close(fig)
# ---- fig 2: the stretch and its majorants
fig,ax=plt.subplots(1,2,figsize=(12,4.8))
for k,(p,s) in enumerate(((2,3.0),(4,2.25))):
    q,lam,(bk,fw)=legs(p,s,depth=2*np.pi); L=abs(lam); a_=ax[k]
    S,U,J,v=fw; half=np.argmax(U.imag<-np.pi) or len(S)
    a_.plot(-bk[0],bk[2],color=B); a_.plot(S,J,color=B,label='true stretch j')
    a_.plot(S,Jreal(S,q,L),color=O,label='J: stretch of the real path (proved)')
    a_.plot(S,1+np.sqrt(1+1/q)*S,color=A,ls='--',label='line 1 + √(1+1/q)·σ (old, tested)')
    a_.plot([-bk[0][-1],0],[1,1],color=O)
    if half<len(S):
        a_.axvline(S[half],color=T2,lw=1,ls=':'); a_.text(S[half]+0.05,0.25,'half-turn\n(depth π)',color=T2,fontsize=9.5)
    a_.set_xlim(-4,S[-1]+0.3); a_.set_ylim(0,min(8,1.15*J.max())); a_.set_xlabel('σ  (back leg left of 0, forward leg right)'); a_.set_ylabel('stretch j')
    a_.set_title('p = a = %g, s = %g'%(p,s),color=T1,fontsize=12)
    if k==0: a_.legend(loc='upper left',frameon=False,fontsize=9.5)
fig.suptitle('Stretch of the path: at most 1 going back, at most the real path’s stretch going forward, down to the half-turn',color=T1,fontsize=12.5)
fig.tight_layout(rect=(0,0.02,1,1)); fig.savefig('figures/fig59-lee-yang-stretch-majorants.png',dpi=150); plt.close(fig)
# ---- fig 3: bound against p
H=json.load(open('gamma_hand_total.json')); TD=json.load(open('gamma_true_distance.json'))
P=[float(k.split(',')[0]) for k in H if k.endswith(',0')]; g=lambda key,f:[H['%g,0'%p][key][f] for p in P]
fig,a_=plt.subplots(figsize=(9.5,5.4))
a_.axhline(1,color=T1,lw=1); a_.text(58,1.02,'must stay under 1',color=T1,fontsize=10,ha='right')
a_.plot(P,g('old','total'),color=A,marker='o',ms=5,label='old skeleton (tested line, Dec 16 morning)')
a_.plot(P,g('J','total'),color=Y,marker='o',ms=5,label='proved stretch J, cut at the half-turn')
a_.plot(P,g('new','total'),color=O,marker='o',ms=5,label='… and Taylor with integral remainder (new)')
a_.plot(P,g('new','floor'),color=T2,lw=1.2,ls='--',label='floor for any size-only bound on this path')
tp=sorted(float(k) for k in TD); a_.plot(tp,[max(abs(complex(r,i)-1) for r,i in zip(TD[str(p) if str(p) in TD else '%g'%p]['re'],TD[str(p) if str(p) in TD else '%g'%p]['im'])) for p in tp],color=B,marker='s',ms=4,label='true distance |F/centre − 1| (quadrature)')
a_.set_xscale('log'); a_.set_xlim(1.0,60); a_.set_ylim(0,1.25); a_.set_xticks([1.1,1.3,1.5,2,3,4,8,20,50]); a_.set_xticklabels(['1.1','1.3','1.5','2','3','4','8','20','50'])
a_.set_xlabel('roundness p  (a = p, the hardest edge)'); a_.set_ylabel('worst value over s')
a_.legend(frameon=False,fontsize=9.5,loc='upper right',bbox_to_anchor=(1,0.78)); a_.set_title('The bound against p: under 1 from p ≈ 1.35 on (was p ≈ 2.6)',color=T1,fontsize=12.5)
fig.tight_layout(rect=(0,0.02,1,1)); fig.savefig('figures/fig60-lee-yang-bound-vs-p.png',dpi=150); plt.close(fig)
# ---- fig 4: disc against half-plane
fig,ax=plt.subplots(1,3,figsize=(13,4.6))
for a_,p in zip(ax,('1.1','1.5','2')):
    d=TD[p]; a_.add_patch(plt.Circle((1,0),1,fill=False,ec=O,lw=1.6,ls='--')); a_.axvline(0,color=A,lw=1.6)
    a_.plot(d['re'],d['im'],'o',color=B,ms=3.5); a_.plot([1],[0],'+',color=T1,ms=9)
    a_.set_aspect('equal'); a_.set_xlim(-0.25,2.25); a_.set_ylim(-1.2,1.2); a_.set_xlabel('Re F/centre'); a_.set_title('p = a = %s'%p,color=T1,fontsize=12)
ax[0].set_ylabel('Im F/centre'); ax[0].text(1.0,-1.13,'disc test',color=T1,fontsize=9.5,ha='center'); ax[0].text(0.04,1.05,'half-plane test: stay right of this line',color=T1,fontsize=9.5)
fig.suptitle('F/centre at 120 values of s from 0.05 to 400 (one dot each). Near p = 1 the dots reach the disc’s rim but stay right of the line',color=T1,fontsize=12.5)
fig.tight_layout(rect=(0,0.02,1,1)); fig.savefig('figures/fig61-lee-yang-disc-vs-half-plane.png',dpi=150); plt.close(fig)
print('figures written')
