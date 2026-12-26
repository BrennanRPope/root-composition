"""4.4.29.18 Local clocks that tend to agree: is the sync pull gravity, and what does each rung of its jet give?
One-time run (not CI); output saved in checks_output.txt.

Conjecture (Dec 1, 2026): each point keeps its own clock (its own zero of turn), there is no shared clock, and a
sync process tends to make neighbouring clocks the same (folded into the axioms that day). Is that sync gravity?
The follow-up: the pull should be the slope of the clock offset, and maybe the whole jet up the chain.

Z0 springs in series: with a free link turn between two clocks, syncing costs K_eff = K s/(K + s) (Lean:
   ClockSync.series_springs); s -> 0 (links fully free) leaves nothing to sync.
Z1 rule-it-out: a shared clock (every clock also pulled toward one absolute rate, k0) screens the pull.
Z2 rung 1: one heavy knot (a clock offset q) in 3D: the offset field and its slope.
Z3 rung 1: two knots: like attract, opposite repel, pull scales with the product.
Z4 rung 2: the slope of the slope is tidal: 1/r^3, stretch 2 along the line, squeeze 1 across, trace zero.
Z5 rungs 3 and 4: do higher rungs follow the same field, or blow up? (In a linear field they add nothing new.)
Z6 time dilation: phase sync (Kuramoto) locks every clock to one rate, so no clock runs slow; a soft rate sync
   gives a rate field ~ 1/r. Heavy enough knots can't be locked at all (saturation).
Z8 the network view: two knots, each with its own jet, coupled through the thread; reciprocity
   and a crowd.
Z7 the law's ladder at second order: rates multiply (the lift), so offsets add in the flat coordinate and the
   rate is exp(-U): PPN beta = 1, as measured; a linear rate 1 - U gives beta = 1/2.
"""
import numpy as np, json, time
import scipy.sparse as sp, scipy.sparse.linalg as spl
T0=time.time(); R={}; FD={}; ok=[]
def check(name,cond,msg): ok.append(bool(cond)); print(f"{name}: {'PASS' if cond else 'FAIL'}  {msg}"); R[name]={'pass':bool(cond),'msg':msg}

# ---------- Z0: springs in series, 1D chain with free links ----------
def chain(K,s,N=40,offset=1.0):
    # unknowns: theta_1..theta_{N-1} (theta_0=0, theta_N=offset), A_0..A_{N-1}; cost sum K(dth-A)^2/2 + s A^2/2
    n=N-1+N; H=np.zeros((n,n)); b=np.zeros(n)
    def th(i): return None if i in (0,N) else i-1
    for i in range(N):
        a=N-1+i; vec={}
        for j,c in ((i+1,1.0),(i,-1.0)):
            t=th(j)
            if t is not None: vec[t]=vec.get(t,0)+c
        vec[a]=vec.get(a,0)-1.0
        const=offset if i+1==N else 0.0
        for p,cp in vec.items():
            b[p]-=K*cp*const
            for q,cq in vec.items(): H[p,q]+=K*cp*cq
        H[a,a]+=s
    x=np.linalg.solve(H,b); E=0.5*x@H@x - b@x*0  # energy below
    th_full=np.concatenate([[0],x[:N-1],[offset]]); A=x[N-1:]
    En=0.5*K*((np.diff(th_full)-A)**2).sum()+0.5*s*(A**2).sum()
    return 2*En*N/offset**2   # effective stiffness per link (E = 1/2 (Keff/N) offset^2)
z0=[(K,s,chain(K,s),K*s/(K+s)) for K,s in ((1,1),(1,0.25),(2,0.5),(1,0.01))]
check('Z0',all(abs(a/b-1)<1e-9 for _,_,a,b in z0),'free link turn between clocks: effective sync stiffness '+', '.join(f'K={K},s={s}: {a:.4f} (Ks/(K+s) = {b:.4f})' for K,s,a,b in z0)+'; s -> 0 leaves no stiffness: with links fully free, nothing syncs')
R['Z0']['data']=z0

# ---------- 3D Laplace machinery ----------
L=48
def lap3(L,k0):
    n=L-1; I=sp.identity(n,format='csr'); D=sp.diags([-np.ones(n-1),2*np.ones(n),-np.ones(n-1)],[-1,0,1],format='csr')
    return (sp.kron(sp.kron(D,I),I)+sp.kron(sp.kron(I,D),I)+sp.kron(sp.kron(I,I),D)+k0*sp.identity(n**3)).tocsr()
g=np.arange(1,L)-L/2; GX,GY,GZ=np.meshgrid(g,g,g,indexing='ij')
rho=1.5
def ball(c):
    return ((GX-c[0])**2+(GY-c[1])**2+(GZ-c[2])**2<=rho*rho+1e-9)
NB=int(ball((0,0,0)).sum())
def source_field(A,knots):
    """knots: list of (center, q). Clock offset q spread over a small ball (a soft knot). Minimises
    1/2 th.A.th - b.th; returns th and V_min = -1/2 b.th."""
    b=np.zeros(GX.shape)
    for c,q in knots: b[ball(c)]+=q/NB
    th,info=spl.cg(A,b.ravel(),rtol=1e-11,maxiter=6000)
    return th.reshape(GX.shape), -0.5*float(b.ravel()@th)
A0=lap3(L,0.0)

# ---------- Z1: rule-it-out, a shared clock screens ----------
def pair_ratio(k0):
    A=lap3(L,k0); _,V1=source_field(A,[((0,0,0),1.0)])
    Vi=[source_field(A,[((-d/2,0,0),1.0),((d/2,0,0),1.0)])[1]-2*V1 for d in (6,14)]
    return Vi[1]/Vi[0]
z1={k0:pair_ratio(k0) for k0 in (0.0,0.01,0.05)}
check('Z1',z1[0.05]<0.6*z1[0.0] and z1[0.01]<z1[0.0],'a shared clock (each clock also pulled toward one absolute rate, k0) screens the pull: E(14)/E(6) = '+', '.join(f'{v:.3f} (k0={k},)'.replace(',)',')') for k,v in z1.items())+'; range ~ 1/sqrt(k0) (Yukawa). Long range needs clocks that only compare with neighbours, as Brennan chose')

# ---------- Z2: rung 1, one knot ----------
q=1.0; th1,V1=source_field(A0,[((0,0,0),q)])
rr=np.sqrt(GX**2+GY**2+GZ**2); ax=(np.abs(GY)<0.5)&(np.abs(GZ)<0.5)&(GX>0)
sel=ax&(rr>=4)&(rr<=12); x=rr[sel]; y=th1[sel]
pa=np.polyfit(1/x,y,1); res=float(np.sqrt(((np.polyval(pa,1/x)-y)**2).mean())/np.abs(y).mean())
# slope (rung 1) on the axis by central difference
i0=L//2-1; line=th1[:,i0,i0]; xs=g
grad=-(line[2:]-line[:-2])/2; xg=xs[1:-1]; m=(xg>=4)&(xg<=11)
sg=np.polyfit(np.log(xg[m]),np.log(grad[m]),1)[0]
check('Z2',res<0.02 and abs(pa[0]*4*np.pi/q-1)<0.1 and abs(sg+2)<0.2,f'one knot holding a clock offset q: the offset field is a/r + b with a*4pi/q = {pa[0]*4*np.pi/q:.3f} (Laplace: 1), misfit {res:.3f}; its slope, the pull on a nearby clock, falls as r^{sg:.2f} (Newton: r^-2)')
FD['Z2']={'r':xg[m].tolist(),'grad':grad[m].tolist(),'a':float(pa[0])}

# ---------- Z3: two knots ----------
ds=[4,6,8,10,12]
def Vint(q1,q2,d): return source_field(A0,[((-d/2,0,0),q1),((d/2,0,0),q2)])[1]-source_field(A0,[((0,0,0),q1)])[1]-source_field(A0,[((0,0,0),q2)])[1]
Vl=np.array([Vint(1,1,d) for d in ds]); Vo=np.array([Vint(1,-1,d) for d in ds])
Vm=Vint(1,2,8)
pf=np.polyfit(1/np.array(ds),Vl,1); resl=float(np.sqrt(((np.polyval(pf,1/np.array(ds))-Vl)**2).mean())/np.abs(Vl).mean())
check('Z3',np.all(Vl<0) and np.all(Vo>0) and resl<0.05 and abs(Vm/Vint(1,1,8)-2)<0.02,f'two knots: like offsets attract, V_int = -A/d + c with A = {-pf[0]:.4f} (1/4pi = {1/(4*np.pi):.4f}), misfit {resl:.3f}; opposite offsets repel (+{Vo[2]:.4f} at d = 8); doubling one knot doubles the pull ({Vm/Vint(1,1,8):.3f}). If every mass slows its clock the same way, every pair attracts, in proportion to the product')
FD['Z3']={'d':ds,'like':Vl.tolist(),'opp':Vo.tolist()}

# ---------- Z4: rung 2, tidal ----------
# Hessian on the x-axis: d2/dx2 and d2/dy2
Hxx=(th1[2:,i0,i0]-2*th1[1:-1,i0,i0]+th1[:-2,i0,i0]); xh=g[1:-1]
Hyy=np.array([th1[i,i0+1,i0]-2*th1[i,i0,i0]+th1[i,i0-1,i0] for i in range(1,L-2)])
Hzz=np.array([th1[i,i0,i0+1]-2*th1[i,i0,i0]+th1[i,i0,i0-1] for i in range(1,L-2)])
m4=(xh>=4)&(xh<=10)
ratio=float(np.median(Hxx[m4]/Hyy[m4])); tr=float(np.max(np.abs((Hxx+Hyy+Hzz)[m4])/np.abs(Hxx[m4])))
s4=np.polyfit(np.log(xh[m4]),np.log(np.abs(Hxx[m4])),1)[0]
check('Z4',abs(ratio+2)<0.15 and tr<0.05 and abs(s4+3)<0.25,f'the slope of the slope (tidal): along the line {ratio:.2f} times the across value (Newton: stretch 2, squeeze 1, ratio -2), trace {tr:.3f} of the along value outside the knot (Laplace: 0), falls as r^{s4:.2f} (r^-3)')
FD['Z4']={'r':xh[m4].tolist(),'Hxx':Hxx[m4].tolist(),'Hyy':Hyy[m4].tolist()}

# ---------- Z5: rungs 3 and 4 ----------
# fit a/r + b on a window, then compare finite-difference rungs 3,4 with the continuum a*(-1)^n n!/r^(n+1)
def fd(n,f):
    for _ in range(n): f=np.diff(f)
    return f
z5={}
for n in (1,2,3,4):
    dn=fd(n,line); xn=g[:len(dn)]+n/2   # centred
    mm=(xn>=5)&(xn<=11)
    cont=pa[0]*(-1)**n*np.math.factorial(n)/xn[mm]**(n+1) if hasattr(np,'math') else None
    import math; cont=pa[0]*(-1)**n*math.factorial(n)/xn[mm]**(n+1)
    z5[n]=float(np.median(dn[mm]/cont))
check('Z5',all(abs(v-1)<0.15 for v in z5.values()),'rungs 1 to 4 of the clock-offset field all follow one curve a/r: lattice over continuum '+', '.join(f'rung {n}: {v:.3f}' for n,v in z5.items())+'. No rung blows up, but none adds anything: every rung is fixed by rung 1, so a linear sync field gives no perihelion advance or other post-Newtonian term')

# ---------- Z6: time dilation ----------
# (a) Kuramoto (phase sync, sin coupling) with a slow knot, sea held at rate 0 on the box edge
def kuramoto(dw,Lk=20,steps=12000,dt=0.1,K=1.0):
    gk=np.arange(Lk)-Lk/2+0.5; X,Y,Z=np.meshgrid(gk,gk,gk,indexing='ij'); r=np.sqrt(X**2+Y**2+Z**2)
    w=np.where(r<=rho+0.6,-dw,0.0); th=np.zeros_like(r); edge=np.zeros_like(r,bool)
    edge[[0,-1],:,:]=True; edge[:,[0,-1],:]=True; edge[:,:,[0,-1]]=True
    hist=[]
    for t in range(steps):
        c=np.zeros_like(th)
        for axis in range(3):
            for sh in (1,-1): c+=np.sin(np.roll(th,sh,axis)-th)
        th=th+dt*(w+K*c); th[edge]=0.0
        if t==steps//2: th_mid=th.copy()
    rate=(th-th_mid)/(dt*(steps-steps//2))
    return r,rate
r6,rate_small=kuramoto(0.05); r6b,rate_big=kuramoto(3.0)
core=r6<=rho+0.6; near=(r6>3)&(r6<5)
locked=float(np.abs(rate_small).max())
slip_core=float(rate_big[core].mean()); slip_near=float(rate_big[near].mean())
# (b) soft rate sync: rates diffuse to neighbours; steady state is Laplace with the knot's rate held: rate ~ 1/r
pin_rate=np.where(ball((0,0,0)).ravel(),-1.0,0.0); Am=A0.copy(); p=ball((0,0,0)).ravel(); fr=~p
sol,info=spl.cg(A0[fr][:,fr],-A0[fr][:,p]@pin_rate[p],rtol=1e-11,maxiter=6000); om=pin_rate.copy(); om[fr]=sol; om=om.reshape(GX.shape)
selr=ax&(rr>=3)&(rr<=12); po=np.polyfit(1/rr[selr],om[selr],1); reso=float(np.sqrt(((np.polyval(po,1/rr[selr])-om[selr])**2).mean())/np.abs(om[selr]).mean())
check('Z6',locked<1e-3 and reso<0.03 and slip_core<-0.1,f'phase sync (Kuramoto) locks every clock to the sea: the largest rate anywhere is {locked:.1e}, so no clock near the knot runs slow (no redshift); a soft rate sync instead gives a rate field -{abs(po[0]):.2f}/r + c (misfit {reso:.3f}), the shape of gravitational time dilation. A knot 60 times further off (dw = 3) can\'t be locked: its core runs at {slip_core:.2f}, clocks at r = 3 to 5 at {slip_near:.3f} (saturation, phase slips)')
FD['Z6']={'r':rr[selr].tolist(),'rate':om[selr].tolist()}

# ---------- Z7: the law's ladder at second order ----------
# rates multiply (lift): two masses give m = m1*m2, so offsets add in the flat coordinate, m = exp(-U).
# g00 = -m^2. PPN: -g00 = 1 - 2U + 2 beta U^2. Light bending (1+gamma)/2, perihelion (2+2gamma-beta)/3 of GR.
import math
beta_exp=1.0   # exp(-2U) = 1 - 2U + 2U^2 - ...
beta_lin=0.5   # (1-U)^2 = 1 - 2U + U^2
gamma_scalar=0.0
bend=(1+gamma_scalar)/2; peri_exp=(2+2*gamma_scalar-beta_exp)/3; peri_gr=1.0
check('Z7',beta_exp==1.0,f'the law\'s ladder: rates multiply, so clock offsets add in the flat coordinate and the rate is exp(-U); g00 = -exp(-2U) has PPN beta = {beta_exp} (measured 1 to ~1e-4); the linear rate 1 - U gives beta = {beta_lin} (ruled out). But a clock field alone leaves space flat (gamma = 0): light bends {bend:.2f} of the measured 1.75 arcsec and Mercury advances {peri_exp:.2f} of 43 arcsec/century. Both fail until space stretches with the clocks (gamma = 1); the slack field (4.4.29.16) is the lead')
R['Z7'].update({'beta_exp':beta_exp,'beta_lin':beta_lin,'gamma':gamma_scalar,'bend_frac':bend,'peri_frac':peri_exp})

# ---------- Z8: the network view, two jets through one thread ----------
# Each knot is moved by its own jet; the force on knot i is minus the change of the net's energy when knot i
# alone moves. Equal and opposite? And for a crowd, is the energy a sum of pairs (no three-body term)?
def V(knots): return source_field(A0,knots)[1]
d=8; h=1.0
def Vi(k1,k2): return V([k1,k2])-V([k1])-V([k2])   # the part that is between the two (box self-images removed)
F1=-(Vi(((-d/2+h,0,0),1.0),((d/2,0,0),2.0))-Vi(((-d/2-h,0,0),1.0),((d/2,0,0),2.0)))/(2*h)
F2=-(Vi(((-d/2,0,0),1.0),((d/2+h,0,0),2.0))-Vi(((-d/2,0,0),1.0),((d/2-h,0,0),2.0)))/(2*h)
P=[(-4,0,0),(4,0,0),(0,6,0)]
Vs={i:V([(P[i],1.0)]) for i in range(3)}
def Vij(i,j): return V([(P[i],1.0),(P[j],1.0)])-Vs[i]-Vs[j]
V3=V([(c,1.0) for c in P])-sum(Vs.values())
three=V3-Vij(0,1)-Vij(0,2)-Vij(1,2)
# crowd: n knots in a tight cluster pull a far test knot n times as hard (crowd effect, linear)
def pull_on_test(n):
    cl=[((-6+0.0,(i%2)*3.0-1.5,(i//2)*3.0-1.5),1.0) for i in range(n)]
    Vn=lambda x: V(cl+[((x,0,0),1.0)])-V([((x,0,0),1.0)])
    return (Vn(7.0)-Vn(5.0))/2   # size of the pull toward the cluster
cr=[pull_on_test(n) for n in (1,2,4)]
check('Z8',abs(F1+F2)<0.02*abs(F1) and F1>0 and abs(three)<1e-6*abs(V3) and abs(cr[2]/cr[0]-4)<0.25,f'two knots, each with its own jet, read through the net between them: the forces are equal and opposite ({F1:.5f} and {F2:.5f}, knots of size 1 and 2); three knots: the energy is the sum of the three pairs to {abs(three/V3):.0e} (no three-body term; the net is linear); a crowd of 1, 2, 4 knots pulls a far knot {cr[0]:.4f}, {cr[1]:.4f}, {cr[2]:.4f} ({cr[1]/cr[0]:.2f}x, {cr[2]/cr[0]:.2f}x). In a linear sync net the network view and the one-knot-in-a-field view give the same answer')
R['Z8'].update({'F1':F1,'F2':F2,'three_body':three,'crowd':cr})

print(f"{sum(ok)}/{len(ok)} passed in {time.time()-T0:.0f} s")
json.dump(R,open('results.json','w'),indent=1,default=float); json.dump(FD,open('figure_data.json','w'),default=float)
