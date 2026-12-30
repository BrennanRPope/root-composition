"""Pictures for 4.1.7.10 (the spinning-Earth test). Run by hand: python3 figures.py (needs matplotlib)."""
import pathlib
import sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
HERE = pathlib.Path(__file__).parent / "figures"
HERE.mkdir(exist_ok=True)
Q, R, BAD, INK, SOFT, PAPER = "#f47230", "#257de0", "#a8a69f", "#0b0b0b", "#5f5e5a", "#fcfcfb"

# se1: the two loops, the one rule, and what was measured
fig=plt.figure(figsize=(10,11),facecolor=PAPER)
T=lambda x,y,s,**k: fig.text(x,y,s,**{**dict(color=INK,va="top",fontsize=12,linespacing=1.35),**k})
arr=lambda ax,p,q,col,**k: ax.annotate("",q,p,arrowprops=dict(arrowstyle="-|>,head_width=.32,head_length=.65",color=col,lw=2.4,shrinkA=0,shrinkB=0,**k))
T(.06,.975,"Once round a spinning thing, and the counts don't meet",fontsize=20,weight="bold")
T(.06,.930,"A hill can't do this: to a hill it's all the same which way round you go. To the spin it isn't.",fontsize=13,color=SOFT)
a=fig.add_axes([.06,.625,.40,.225]); a.set_aspect("equal"); a.set_xlim(-2.6,2.6); a.set_ylim(-1.65,1.65); a.axis("off")
a.add_patch(plt.Circle((0,0),1,fc="#dfeafa",ec=INK,lw=1.4)); a.text(0,0,"Earth,\nfrom above\nthe pole",ha="center",va="center",fontsize=10.5,color=INK)
t=np.radians(np.linspace(102,436,80)); a.plot(1.22*np.cos(t),1.22*np.sin(t),color=R,lw=2.4); arr(a,(1.22*np.cos(t[-2]),1.22*np.sin(t[-2])),(1.22*np.cos(t[-1]+.09),1.22*np.sin(t[-1]+.09)),R)
u=np.radians(np.linspace(80,-257,80)); a.plot(1.47*np.cos(u),1.47*np.sin(u),color=R,lw=2.4,ls=(0,(4,2))); arr(a,(1.47*np.cos(u[-2]),1.47*np.sin(u[-2])),(1.47*np.cos(u[-1]-.08),1.47*np.sin(u[-1]-.08)),R)
a.plot(0,1.34,"o",color=INK,ms=9)
a.text(1.78,.2,"solid, east:\nfewer ticks",fontsize=11.5,va="center"); a.text(-1.78,.2,"dashed, west:\nmore ticks",fontsize=11.5,va="center",ha="right")
T(.06,.898,"Relativity: clocks flown round the world",weight="bold",fontsize=13.5)
b=fig.add_axes([.54,.625,.40,.225]); b.set_aspect("equal"); b.set_xlim(-2.6,2.6); b.set_ylim(-1.65,1.65); b.axis("off")
A,B,C,D=(-1.3,-.7),(-.35,.7),(.35,-.7),(1.3,.7)
b.plot([A[0],B[0],D[0]],[A[1],B[1],D[1]],color=Q,lw=2.4); b.plot([A[0],C[0],D[0]],[A[1],C[1],D[1]],color=Q,lw=2.4,ls=(0,(4,2)))
arr(b,(-2.2,-.7),(-1.38,-.7),Q); arr(b,(1.3,.7),(2.15,.7),Q); b.plot(*A,"o",color=INK,ms=8); b.plot(*D,"o",color=INK,ms=8)
b.text(0,0,"9 square\ncentimetres",ha="center",va="center",fontsize=10.5)
s=np.radians(np.linspace(205,335,50)); b.plot(1.95*np.cos(s),.55+1.95*np.sin(s),color=SOFT,lw=1.5); arr(b,(1.95*np.cos(s[-2]),.55+1.95*np.sin(s[-2])),(1.95*np.cos(s[-1]),.55+1.95*np.sin(s[-1])),SOFT)
b.text(0,1.2,"the table turns with the Earth",ha="center",fontsize=10.5,color=SOFT)
T(.54,.898,"Quantum: one neutron, two roads",weight="bold",fontsize=13.5)
fig.patches.append(plt.Rectangle((.06,.503),.88,.105,transform=fig.transFigure,fc="#f1f0ec",ec="none"))
T(.5,.598,"left over  =  2 × spin × area ÷ (light's speed)²",ha="center",fontsize=15,weight="bold")
T(.27,.563,"once round the equator:\n207 billionths of a second",ha="center",color=R,fontsize=12.5,weight="bold")
T(.73,.563,"round the neutron's loop: 185 million billion\ntimes less, yet a quarter turn of its arrow",ha="center",color="#b84a10",fontsize=12.5,weight="bold")
c=fig.add_axes([.06,.115,.88,.275]); c.set_facecolor(PAPER); c.set_xlim(-.12,2.12); c.set_ylim(-.35,3.15)
T(.06,.462,"What was measured, as a share of what the count gives",fontsize=15.5,weight="bold")
T(.06,.430,"Band: what the test lets through. Dot: the reading it judges. Ring: another printed reading, not judged.",color=SOFT)
for x in (0,.5,2): c.axvline(x,color=BAD,lw=1.2,ls=(0,(3,3)),zorder=0)
c.axvline(1,color=INK,lw=1.2,zorder=0)
for y,lo,hi,dot,rings,col,name,say in ((2.35,.76,1.24,1.06,(.84,.64),R,"Clocks flown, 1971","tells to about a quarter"),(1.25,.95,1.05,1.029,(1.053,1.136),Q,"Neutrons, 1980","tells to about 5 in 100"),(.15,.994,1.006,1.0,(),Q,"Atoms, 2022","tells to about 1 in 10,000 (band drawn far too wide)")):
    c.barh(y,hi-lo,left=lo,height=.36,color=col,alpha=.38,zorder=2); c.plot(dot,y,"o",color=col,mec=INK,ms=9,zorder=4)
    for r in rings: c.plot(r,y,"o",mfc="none",mec=INK,ms=8,zorder=3)
    for r,s,at,side in {"Clocks flown, 1971":((.64,"first analysis",.71,"right"),(.84,"simple treatment",.76,"left")),"Neutrons, 1980":((1.053,"two earlier readings:\n1.05 and 1.14, both outside the band",1.19,"left"),)}.get(name,()):
        c.text(at,y if name[0]=="N" else y-.33,s,fontsize=10.5,color=INK,va="center",ha=side,linespacing=1.25,bbox=dict(fc=PAPER,ec="none",pad=1),zorder=1)
    c.text(-.1,y+.45,name,fontsize=13,weight="bold",va="center",bbox=dict(fc=PAPER,ec="none",pad=1.5)); c.text(2.1,y+.45,say,fontsize=11.5,va="center",ha="right",bbox=dict(fc=PAPER,ec="none",pad=1.5))
c.set_yticks([]); c.set_xticks([0,.5,1,2]); c.set_xticklabels(["no spin effect","half","the count","twice"]); c.tick_params(colors=SOFT,labelsize=11.5,length=3)
for s in ("left","right","top"): c.spines[s].set_visible(False)
c.spines["bottom"].set_color("#b9b8b2")
T(.06,.067,"The measurements are published, and were known when the test was written.\nDrawings not to scale.",fontsize=11,color=SOFT)
save_small(fig, HERE / "se1_two_loops.png", dpi=110)
plt.close(fig)

# se2: the count and its rivals
fig=plt.figure(figsize=(10,10.2),facecolor=PAPER); ax=fig.add_axes([0,0,1,1]); ax.set_xlim(0,10); ax.set_ylim(10.2,0); ax.axis("off")
T=lambda x,y,s,**k: ax.text(x,y,s,**{**dict(color=INK,va="center",fontsize=12.5,linespacing=1.3),**k})
T(.6,.5,"The spinning Earth: the count gets through",fontsize=20.5,weight="bold")
T(.6,.98,"One count of ticks, taken round a loop, against three measurements. Then every rival.",fontsize=13,color=SOFT)
X=(5.35,7.0,8.65)
for x,a,b,c in zip(X,("Clocks","Neutron","Atoms"),("tells to a quarter","to 5 in 100","to 1 in 10,000"),(R,Q,Q)):
    T(x,1.72,a,ha="center",fontsize=14.5,weight="bold"); T(x,2.06,b,ha="center",fontsize=11,color=SOFT); ax.plot([x-.7,x+.7],[2.3,2.3],color=c,lw=3)
def through(x,y): ax.text(x,y,"through",ha="center",va="center",fontsize=11.5,color=INK,bbox=dict(boxstyle="round,pad=.38",fc="#dcead8",ec="#4d8a43",lw=1.1))
def caught(x,y): ax.text(x,y,"caught",ha="center",va="center",fontsize=11.5,color="white",weight="bold",bbox=dict(boxstyle="round,pad=.38",fc="#4a4945",ec="none"))
ax.add_patch(plt.Rectangle((.4,2.5),9.2,.92,fc="#eaf3e7",ec="none"))
T(.6,2.8,"The count",fontsize=14.5,weight="bold"); T(.6,3.14,"twice the spin times the area",fontsize=11.5,color=SOFT)
for x,v in zip(X,("1.06 of the count","1.03, its last reading","1.0000 of the count")): through(x,2.8); T(x,3.19,v,ha="center",fontsize=10.5,color=SOFT)
rows=(("No spin effect","speed over the ground is all that matters","ccc"),("Half of it","","ccc"),("Twice","","ccc"),("A hill","ticks go by place only","ccc"),("Old time, new waves","clocks never slow","ctt"),("An arrow deaf to spin","with good clocks","tcc"),("Spin against the Sun","and not against the stars","ttc"))
y=3.88
for n,s,m in rows:
    T(.6,y-(.14 if s else 0),n,fontsize=13.5,weight="bold")
    if s: T(.6,y+.17,s,fontsize=11,color=SOFT)
    for x,k in zip(X,m): (through if k=="t" else caught)(x,y)
    y+=.68; ax.plot([.6,9.4],[y-.34]*2,color="#dddcd6",lw=.8)
y+=.1; T(.6,y-.14,"A true \"now\", hidden",fontsize=13.5,weight="bold"); T(.6,y+.17,"at rest against the stars",fontsize=11,color=SOFT)
for x in X: through(x,y)
T(.6,y+.68,"This one gives every number the same. The test said beforehand that nothing here could stop it.",fontsize=11.5,color=SOFT)
T(.6,y+1.06,"Each of the other seven is caught at least once. No one measurement would have been enough.",fontsize=12.5)
save_small(fig, HERE / "se2_count_and_rivals.png", dpi=110)
