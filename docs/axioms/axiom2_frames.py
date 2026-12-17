# Picture for the axioms 2 and 3 proposal: points and neighbours, own zero, own motion, agreement.
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
fig, axes = plt.subplots(1, 4, figsize=(15, 4.2))
pts = [(0,0),(1,0),(2,0),(0,1),(1,1),(2,1)]
edges = [(0,1),(1,2),(3,4),(4,5),(0,3),(1,4),(2,5)]
rng = np.random.default_rng(3)
ang = rng.uniform(0, 2*np.pi, len(pts))
size = rng.uniform(0.18, 0.32, len(pts))
def base(ax, title):
    for a,b in edges:
        ax.plot([pts[a][0],pts[b][0]],[pts[a][1],pts[b][1]],color="#bbbbbb",lw=2,zorder=0)
    ax.set_xlim(-0.5,2.5); ax.set_ylim(-0.6,1.6); ax.set_aspect("equal"); ax.axis("off")
    ax.set_title(title, fontsize=11)
def clock(ax,p,a,r,color="#2a6fdb"):
    c=plt.Circle(p,r,fill=False,color=color,lw=2); ax.add_patch(c)
    ax.plot([p[0],p[0]+r*np.cos(a)],[p[1],p[1]+r*np.sin(a)],color=color,lw=2)
ax=axes[0]; base(ax,"2a  points and neighbours\n(a collection, 1a; linked)")
for p in pts: ax.plot(*p,"o",color="#333333",ms=8)
ax=axes[1]; base(ax,"2b  own zero\n(each clock's hand and size its own)")
for p,a,r in zip(pts,ang,size): clock(ax,p,a,r)
ax=axes[2]; base(ax,"2c  own motion\n(no point can tell it is moving)")
for p,a,r in zip(pts,ang,size): clock(ax,p,a,r)
for i in (1,4): ax.annotate("",xy=(pts[i][0]+0.45,pts[i][1]-0.38),xytext=(pts[i][0],pts[i][1]-0.38),arrowprops=dict(arrowstyle="->",color="#d0661a",lw=2))
ax=axes[3]; base(ax,"3  agreement\n(each step, neighbours pull closer)")
mean=np.angle(np.mean(np.exp(1j*ang)))
for p,a,r in zip(pts,ang,size):
    clock(ax,p,a,r,color="#cfd8ea")
    clock(ax,p,a+0.6*np.angle(np.exp(1j*(mean-a))),r)
plt.tight_layout(); plt.savefig("axiom2_frames.png",dpi=130)
