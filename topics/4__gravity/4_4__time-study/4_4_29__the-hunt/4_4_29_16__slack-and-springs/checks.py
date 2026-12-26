"""4.4.29.16 The slack test, with the net as springs. A research check, started by hand; output saved in checks_output.txt.
K1a records a miss (tools/checks_known_misses.txt).

K1 rule-it-out: a plain Hooke spring net (2D triangular, edge held) with a knot that draws in slack.
K2 the loose coil as a spring mattress (3D): the width at each point is a spring, tied to its neighbours
   (stiffness k1) and to its own rest width (stiffness k0, the coil's own Hooke spring). A knot pins the
   width to zero in its core. Pull between two knots, with and without the coil's own spring.
K3 a knot that keeps winding: the width can't go below zero, so the fully drawn region grows with the slack.
K4 the rope itself: how far the loose coil's dip reaches around a tangle, against its stiffness.
K5 frame dragging: a twisted knot in a 3D spring net, and the pattern of the turn it drags around it.
"""
import numpy as np, json, time, sys
import scipy.sparse as sp, scipy.sparse.linalg as spl
T0=time.time(); R={}; FD={}
def fit(x,y): return np.polyfit(x,y,1)
ok=[]
def check(name,cond,msg): ok.append(bool(cond)); print(f"{name}: {'PASS' if cond else 'FAIL'}  {msg}")

# ---------- K1: plain spring net, 2D triangular, linear elasticity ----------
def trinet(Rad):
    pts=[];idx={}
    for i in range(-Rad-2,Rad+3):
        for j in range(-Rad-2,Rad+3):
            x=i+0.5*j; y=j*np.sqrt(3)/2
            if x*x+y*y<=Rad*Rad: idx[(i,j)]=len(pts); pts.append((x,y))
    pts=np.array(pts); E=[]
    for (i,j),a in idx.items():
        for di,dj in ((1,0),(0,1),(-1,1)):
            b=idx.get((i+di,j+dj))
            if b is not None: E.append((a,b))
    return pts,np.array(E),idx
def solve_net(pts,E,knots,s,Rad):
    n=len(pts); d=pts[E[:,1]]-pts[E[:,0]]; d/=np.linalg.norm(d,axis=1)[:,None]
    rows=[];cols=[];vals=[]
    for e,(a,b) in enumerate(E):
        nn=np.outer(d[e],d[e])
        for p,q,sg in ((a,a,1),(b,b,1),(a,b,-1),(b,a,-1)):
            for r in range(2):
                for c in range(2): rows.append(2*p+r);cols.append(2*q+c);vals.append(sg*nn[r,c])
    K=sp.csr_matrix((vals,(rows,cols)),shape=(2*n,2*n))
    f=np.zeros(2*n); rest=np.zeros(len(E))
    for k in knots:
        for e,(a,b) in enumerate(E):
            if a==k or b==k: rest[e]-=s
    # prestrain: spring wants length 1+rest -> force pulls ends together by -rest
    for e,(a,b) in enumerate(E):
        if rest[e]!=0:
            f[2*a:2*a+2]+= -rest[e]*d[e]   # shortened spring pulls a toward b
            f[2*b:2*b+2]+= rest[e]*d[e]
    r=np.linalg.norm(pts,axis=1); free=np.where(r<Rad-1.01)[0]
    fi=np.ravel([[2*i,2*i+1] for i in free])
    u=np.zeros(2*n); u[fi]=spl.spsolve(K[fi][:,fi].tocsc(),f[fi])
    U=u.reshape(-1,2); ext=np.einsum('ij,ij->i',U[E[:,1]]-U[E[:,0]],d)-rest
    En=0.5*(ext**2).sum()
    return U,ext,En,d
Rad=40; pts,E,idx=trinet(Rad); c0=idx[(0,0)]; s=0.05
U,ext,E1,dirs=solve_net(pts,E,[c0],s,Rad)
r=np.linalg.norm(pts,axis=1); m=(r>3)&(r<25)
ur=np.einsum('ij,ij->i',U,pts/np.maximum(r,1e-9)[:,None])
# fixed edge: u_r = B(1/r - r/Rad^2)
Mx=np.stack([r[m],1/r[m]],1); coef=np.linalg.lstsq(Mx,ur[m],rcond=None)[0]; Aco,B=map(float,coef)
res=float(np.sqrt(((Mx@coef-ur[m])**2).mean())/np.abs(ur[m]).mean())
check('K1a',res<0.05 and abs(Aco*20)<0.2*abs(B/20),f'one knot: the net is drawn in as u_r = A r + B/r with B = {B:.4f}, A = {Aco:.2e} (the held edge), misfit {res:.3f}: 2D elasticity, u ~ 1/r')
mid=0.5*(pts[E[:,0]]+pts[E[:,1]]); rm=np.linalg.norm(mid,axis=1); rad=np.abs(np.einsum('ij,ij->i',dirs,mid/np.maximum(rm,1e-9)[:,None]))>0.95
sel=rad&(rm>3)&(rm<20); p=fit(np.log(rm[sel]),np.log(np.abs(ext[sel])))
check('K1b',abs(p[0]+2)<0.25,f'radial strands tighten as r^{p[0]:.2f} (elasticity: r^-2)')
dlist=[4,6,8,10,12,14]; Eint=[]
for dd in dlist:
    a=idx[(-dd//2,0)]; b=idx[(dd-dd//2,0)]
    Ea=solve_net(pts,E,[a],s,Rad)[2]; Eb=solve_net(pts,E,[b],s,Rad)[2]
    Eab=solve_net(pts,E,[a,b],s,Rad)[2]; Eint.append(Eab-Ea-Eb)
Eint=np.array(Eint)
check('K1c',np.max(np.abs(Eint))<0.03*E1,f'two knots: interaction {np.round(Eint/E1,4).tolist()} x E1 at d={dlist}; a 2D pull would grow as log d. The plain spring net does not pull (Eshelby: point dilatations in an isotropic solid do not interact)')
R['K1']=dict(A=Aco,B=B,misfit=res,strain_slope=float(p[0]),E1=E1,d=dlist,Eint_over_E1=(Eint/E1).tolist())
FD['K1']=dict(r=r[m][::7].tolist(),ur=ur[m][::7].tolist(),rm=rm[sel].tolist(),ext=np.abs(ext[sel]).tolist(),d=dlist,Eint=(Eint/E1).tolist())
print(f'  K1 took {time.time()-T0:.1f}s'); sys.stdout.flush()

# ---------- K2/K3: the loose coil as a 3D spring mattress ----------
L=64
def lap3(L,k0):
    n=L-1; I=sp.identity(n,format='csr'); D=sp.diags([-np.ones(n-1),2*np.ones(n),-np.ones(n-1)],[-1,0,1],format='csr')
    A=sp.kron(sp.kron(D,I),I)+sp.kron(sp.kron(I,D),I)+sp.kron(sp.kron(I,I),D)
    return (A+k0*sp.identity(n**3)).tocsr()
g=np.arange(1,L)-L/2; GX,GY,GZ=np.meshgrid(g,g,g,indexing='ij')
def mattress(A,cores,k0):
    """cores: list of (center, radius, V). Pinned u=V inside. Returns u and energy 1/2 u^T A u."""
    pin=np.zeros(GX.shape,bool); val=np.zeros(GX.shape)
    for (cx,cy,cz),rho,V in cores:
        msk=(GX-cx)**2+(GY-cy)**2+(GZ-cz)**2<=rho*rho+1e-9; pin|=msk; val[msk]=V
    p=pin.ravel(); fr=~p; u=val.ravel().copy()
    rhs=-A[fr][:,p]@u[p]
    sol,info=spl.cg(A[fr][:,fr],rhs,rtol=1e-10,maxiter=4000); u[fr]=sol
    return u.reshape(GX.shape), 0.5*float(u@(A@u))
rho=2.0
A0=lap3(L,0.0)
u1,E1m=mattress(A0,[((0,0,0),rho,-1.0)],0)
C0=2*E1m
rr=np.sqrt(GX**2+GY**2+GZ**2); sel=(rr>4)&(rr<12)&(np.abs(GY)<0.5)&(np.abs(GZ)<0.5)
Xr=1/rr[sel]; Y=-u1[sel]; pa=np.polyfit(Xr,Y,1); resa=float(np.sqrt(((np.polyval(pa,Xr)-Y)**2).mean())/Y.mean())
p2=fit(np.log(rr[sel]),np.log(-u1[sel]))
check('K2a',resa<0.02 and abs(pa[0]*4*np.pi/C0-1)<0.25,f'no own spring (k0 = 0): the dip is a/r + b (Laplace in 3D, b from the held box edge), a = {pa[0]:.2f}, misfit {resa:.3f}; capacitance C0 = {C0:.2f}, a*4pi/C0 = {pa[0]*4*np.pi/C0:.2f}')
dl=[6,8,10,12,14]; Ei=[]
for dd in dl:
    a=(-dd/2,0,0); b=(dd/2,0,0)
    _,Ea=mattress(A0,[(a,rho,-1.0)],0); _,Eb=mattress(A0,[(b,rho,-1.0)],0); _,Eab=mattress(A0,[(a,rho,-1.0),(b,rho,-1.0)],0)
    Ei.append(Eab-Ea-Eb)
Ei=np.array(Ei); dl=np.array(dl,float)
pb=np.polyfit(1/dl,Ei,1); Afit=float(-pb[0]); resb=float(np.sqrt(((np.polyval(pb,1/dl)-Ei)**2).mean())/abs(Ei).mean())
pexp=fit(np.log(dl),np.log(-Ei))
check('K2b',(Ei<0).all() and resb<0.03 and abs(Afit/(C0**2/(4*np.pi))-1)<0.3,f'two knots both pinned to width zero attract: E_int = -A/d + c (energy 1/d, so force 1/d^2), A = {Afit:.2f} against C0^2/(4 pi) = {C0**2/(4*np.pi):.2f}, misfit {resb:.3f}')
# product rule and sign
dd=10; a=(-5,0,0); b=(5,0,0)
_,Ea=mattress(A0,[(a,rho,-1.0)],0); _,Eh=mattress(A0,[(b,rho,-0.5)],0); _,Eah=mattress(A0,[(a,rho,-1.0),(b,rho,-0.5)],0)
_,Ep=mattress(A0,[(b,rho,+1.0)],0); _,Eap=mattress(A0,[(a,rho,-1.0),(b,rho,+1.0)],0)
Ehalf=Eah-Ea-Eh; Eopp=Eap-Ea-Ep; Efull=Ei[2]
check('K2c',abs(Ehalf/Efull-0.5)<0.05 and Eopp>0,f'pull scales as the product of dip depths (half-depth knot: {Ehalf/Efull:.3f} of the full pull); a knot pushing the width UP would repel ({Eopp:.3f} > 0). Tangles always pull the width down to zero, so every pair attracts')
# own spring k0>0: screened
scr={}
for k0 in (0.01,0.05):
    Ak=lap3(L,k0); vals=[]
    for dd in (6,10,14):
        a=(-dd/2,0,0); b=(dd/2,0,0)
        _,Ea=mattress(Ak,[(a,rho,-1.0)],k0); _,Eb=mattress(Ak,[(b,rho,-1.0)],k0); _,Eab=mattress(Ak,[(a,rho,-1.0),(b,rho,-1.0)],k0)
        vals.append(Eab-Ea-Eb)
    scr[k0]=vals
ratio0=Ei[4]/Ei[0]; r1=scr[0.01][2]/scr[0.01][0]; r5=scr[0.05][2]/scr[0.05][0]
check('K2d',r5<r1<ratio0,f'giving the coil its own Hooke spring k0 screens the pull: E(14)/E(6) = {ratio0:.3f} (k0=0), {r1:.3f} (0.01), {r5:.3f} (0.05); range ~ 1/sqrt(k0) (Yukawa). Long range needs the loose coil to have no spring of its own')
R['K2']=dict(C0=C0,dip_a=float(pa[0]),dip_b=float(pa[1]),dip_slope=float(p2[0]),Eint_fit=pb.tolist(),d=dl.tolist(),Eint=Ei.tolist(),Eint_slope=float(pexp[0]),A=Afit,A_theory=C0**2/(4*np.pi),half=float(Ehalf/Efull),opposite=float(Eopp),screened={str(k):v for k,v in scr.items()})
FD['K2']=dict(r=rr[sel].tolist(),u=(-u1[sel]).tolist(),d=dl.tolist(),Eint=(-Ei).tolist(),scr={str(k):[-x for x in v] for k,v in scr.items()},scr_d=[6,10,14])
print(f'  K2 took {time.time()-T0:.1f}s'); sys.stdout.flush()
# K3: horizon. Fully drawn ball of radius Rb pinned at width zero (u=-1); the slack it holds is its flux Q = C(Rb).
Rb=[2,3,4,5,6]; Q=[]
for rb in Rb:
    _,Eb=mattress(A0,[((0,0,0),rb,-1.0)],0); Q.append(2*Eb)
Q=np.array(Q); p3=fit(Q,np.array(Rb,float)); res3=float(np.sqrt(((np.polyval(p3,Q)-np.array(Rb))**2).mean()))
check('K3',res3<0.1 and abs(p3[0]*4*np.pi-1)<0.3,f'a knot that keeps winding: the fully drawn region (width zero) grows in step with the slack it holds, R = {p3[0]:.4f} Q + {p3[1]:.2f}, misfit {res3:.3f} (continuum R = Q/4pi, slope {1/(4*np.pi):.4f}); linear in the slack, as a horizon is linear in mass (r_s = 2GM/c^2)')
R['K3']=dict(R=Rb,Q=Q.tolist(),slope=float(p3[0]),theory=1/(4*np.pi))
FD['K3']=dict(R=Rb,Q=Q.tolist())
print(f'  K3 took {time.time()-T0:.1f}s'); sys.stdout.flush()

# ---------- K4: the rope's loose coil, how far its dip reaches ----------
sys.path.insert(0,'.')
from rope2d import single_tail
tails={}
for lam in (0.25,0.0625):
    xs,dw=single_tail(lam); tails[lam]=(xs,dw)
xi={}
for lam,(xs,dw) in tails.items():
    m=(xs>3)&(xs<9)&(dw>1e-6); q=fit(xs[m],np.log(dw[m])); xi[lam]=-1/q[0]
check('K4',xi[0.0625]>1.3*xi[0.25],f"in the rope, the loose coil's dip reaches further when it is softer: decay length {xi[0.25]:.2f} at lambda=1/4 (the held electron's value), {xi[0.0625]:.2f} at 1/16. The electron's loose coil is a screened spring: short range, as 4.4.29.5 found")
R['K4']={str(k):v for k,v in xi.items()}
FD['K4']={str(k):dict(x=v[0].tolist(),dw=v[1].tolist()) for k,v in tails.items()}

# ---------- K5: frame dragging (rule-it-out: the loose coil's width is a plain number, so it can carry no turn) ----------
from k5_drag import drag
Ld=41; g5,wz,U5=drag(L=Ld,phi=0.01); m5=Ld//2; ks=np.arange(4,10)
ax=np.array([wz[m5,m5,m5+k] for k in ks]); eq=np.array([wz[m5+k,m5,m5] for k in ks]); dg=np.array([wz[m5,m5+k,m5+k] for k in ks])
s5=fit(np.log(ks),np.log(ax))[0]; rat=float((eq/ax).mean()); rat45=float((dg*(np.sqrt(2)*ks)**3/(ax*ks**3)).mean())
g2,wz2,_=drag(L=Ld,phi=0.02); lin=float(wz2[m5,m5,m5+6]/wz[m5,m5,m5+6])
check('K5',abs(s5+3)<0.15 and abs(rat+0.5)<0.1 and abs(rat45-0.25)<0.06 and abs(lin-2)<1e-6,
 f'a twisted knot in a 3D spring net drags the net around it: the local turn falls as r^{s5:.2f} on the axis, the equator turns the other way at {rat:.2f} of the axis value, 45 degrees at {rat45:.2f}; the Lense-Thirring pattern 3(J.r)r - J gives r^-3, -0.50, +0.25. Doubling the twist doubles the drag ({lin:.3f})')
R['K5']=dict(slope=float(s5),equator_ratio=rat,diag_ratio=rat45,linear=lin,axis=ax.tolist(),eq=eq.tolist(),r=ks.tolist())
FD['K5']=dict(r=ks.tolist(),axis=ax.tolist(),eq=(-eq).tolist(),slice=wz[:,m5,:].tolist())
json.dump(R,open('results.json','w'),indent=1); json.dump(FD,open('figure_data.json','w'))
print(f'{sum(ok)}/{len(ok)} passed in {time.time()-T0:.0f} s')
