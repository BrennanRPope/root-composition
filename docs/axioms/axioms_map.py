"""Draws docs/axioms/axioms_map.png: the operation at the centre, what is proved from it in Lean, what is derived but only
checked numerically, the limits the axioms set (the outer ring), and, outside, what is unproven (added by hand), open, or ruled out. Rerun after any change
to docs/AXIOMS.md's lists."""
import os, sys, pathlib, textwrap
import matplotlib; matplotlib.use('Agg')
import matplotlib.pyplot as plt, numpy as np
from matplotlib.patches import Circle, Wedge
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
from axioms_lists import read
import matplotlib.patheffects as pe

HERE = os.path.dirname(os.path.abspath(__file__))
# The rings come from docs/AXIOMS.md (section 2's headings and corollaries, and the Limits table), read by
# axioms_lists.py: green holds what is proved in Lean, blue what is checked numerically or a reading not proved.
headings, cors, limits = read()
tag = lambda ids: '\n(' + textwrap.fill(', '.join(ids), 12) + ')' if ids else ''
items = []   # each heading followed by its corollaries, so a result sits next to what leans on it
for h in headings:
    items.append((h['label'] + tag(h['ids']), h['lean'], True, h['side']))
    items += [(c['label'] + tag(c['ids']), c['lean'], False, c['side']) for c in cors if c['under'] == h['num']]
# Clockwise from the top each ring holds the mathematics (AXIOMS.md Part I) first, then the physics (Part II).
order = lambda xs: [x for x in xs if x[-1] == 'math'] + [x for x in xs if x[-1] == 'physics']
lean_items = order([(t, hd, sd) for t, ln, hd, sd in items if ln])
checked_items = order([(t, hd, sd) for t, ln, hd, sd in items if not ln])
rings=[  # (inner radius, outer radius, colour, label, items as (text, is a heading))
 (1.6,5.7,'#2a9d6f','core theorems (Lean)',lean_items),
 (5.7,7.9,'#3d7cc9','core results, numerical only',checked_items),
 (7.9,9.5,'#5b6573','limits: where the theory stops',order([(l['label'] + tag([l['id']]), False, l['side']) for l in limits])),
]
# Outside the rings, from AXIOMS.md sections 4 to 6 (kept here by hand: their entries are long and change rarely).
outer=[('#e08a1e','unproven',['two stiffnesses (8, 1/4)','width cost (w² − 1)²','loose coil with\nno own spring','named readings: a hidden order,\na far step that adds, any two pages\ncan share a table, combined picks,\na log of shared events, each with an\naction, points as units of the grid,\nparticles passing between','the sizes\nħ and G (C53)','masses slow\nclocks alike',"Newton's static pull\n(frame dragging)",'Riemann hypothesis,\ntreated as proved']),
       ('#8a5cc2','open, asked',['frame sync gives\nEinstein, so Kerr\n(C80): core result?','Kerr from\na shift (C26)','sync form:\nrates or phases?','does sync settle\nexactly?','longer memory\n(x ≥ 3)?',"what puts the net\nat its critical point?",'what sets\na mass?',"what sets a\nbody's pull?",'where quark\ncolour comes from','derive the\nnamed readings','append-only log (C25)']),
       ('#c94a4a','ruled out',['exponential clock\nand rulers (C79)','rate sync\nstretches (4.4.29.21)','slack curves\nspace (4.4.29.20)','clocks alone\nas gravity (γ = 0)','a shared clock\n(screens)','masses as squared\nturn counts (C89)','quark colour from\nrulers or grid (C83, C85)','quark binding from\ntwo coils (C92)','entanglement from\na shared start (C71)','long threads that\nsync (C73, C95)','plain spring net pulls','coils on links alone','sources from\nbare masses (4.4.29.27)','negative energy,\nread literally (C76)','the throat returns\nthe record (C77)'])]
fig,ax=plt.subplots(figsize=(16,20.2)); ax.set_aspect('equal'); ax.axis('off'); ax.set_xlim(-13.4,13.4); ax.set_ylim(-18.0,14.2)
ax.add_patch(Circle((0,0),1.85,color='#1f2a36'))
ax.text(0,1.3,'AXIOMS',ha='center',va='center',color='#9fe0c4',fontsize=9,weight='bold')
ax.text(0,0.62,'a ∘ₖ b =\na + b + k·ab',ha='center',va='center',color='white',fontsize=11.5,weight='bold')
ax.text(0,-0.78,'mathematics: this alone\n\nphysics adds: local frames,\nlocality, agreement,\nnamed readings',ha='center',va='center',color='#9fe0c4',fontsize=7.2)
for r0,r1,col,lab,items in rings:
    ax.add_patch(Wedge((0,0),r1,0,360,width=r1-r0,color=col,alpha=0.18))
    ax.add_patch(Circle((0,0),r1,fill=False,color=col,lw=1.5))
    n=len(items)
    radii=[2.75,5.1,4.0] if r0<1.7 else [6.35,7.3] if r0<7.0 else [8.7]   # stagger crowded rings
    m=sum(1 for x in items if x[-1]=='math')
    for cutline in (0,m):   # where the mathematics starts and where the physics does
        a=np.pi/2-2*np.pi*cutline/n
        ax.plot([r0*np.cos(a),r1*np.cos(a)],[r0*np.sin(a),r1*np.sin(a)],color='#1f2a36',lw=1.6,ls=(0,(4,3)),alpha=0.8)
    for i,(t,head,sd) in enumerate(items):
        a=np.pi/2-2*np.pi*(i+0.5)/n; rr=radii[1 if i==n-1 and i and i%len(radii)==0 and len(radii)>1 else i%len(radii)]   # the last mark never sits level with the first beside it
        x,y=rr*np.cos(a),rr*np.sin(a)
        ax.text(x,y,t,ha='center',va='center',fontsize=7.9 if r0<1.7 else 8.6,color='#1f2a36' if sd=='math' else '#5b2f8f',weight='bold' if head else 'normal',path_effects=[pe.withStroke(linewidth=3,foreground='#eef3f1')])
# outer marks as three arcs of boxes
angles={'unproven':(165,15),'open, asked':(-12,-168),'ruled out':(-92,-186)}
for col,lab,items in outer:
    a0,a1=angles[lab]; n=len(items)
    if lab!='ruled out': ax.add_patch(Wedge((0,0),9.7,min(a0,a1),max(a0,a1),width=0.12,color=col))
    for i,t in enumerate(items):
        a=np.radians(a0+(a1-a0)*(i+0.5)/n); R=((11.4 if i%2==0 else 12.4) if lab=='unproven' else (10.8 if i%2==0 else 11.9)); x,y=R*np.cos(a),R*np.sin(a)
        if lab=='ruled out': x,y=-8.4+4.2*(i%5),-14.0-1.2*(i//5)  # a grid below the circle: rows of five
        ax.text(x,y,t,ha='center',va='center',fontsize=9,color='#1f2a36',bbox=dict(boxstyle='round,pad=0.35',fc='white',ec=col,lw=1.6))
    am=np.radians((a0+a1)/2); lx,ly={'unproven':(2.2,13.3),'open, asked':(12.4,-0.75),'ruled out':(-8.4,-13.1)}[lab]
    ax.text(lx,ly,lab,ha='center',va='center',fontsize=12,color=col,weight='bold')
ax.text(0,-17.6,'Bold: a core result heading; plain: a corollary.   Green: proved in Lean.   Blue: checked numerically, or a reading not proved.   Grey ring: limits, where the theory stops.   Orange: added by hand (unproven).   Purple: open, waiting.   Red: tried and ruled out.\nDark text: the mathematics, Root Composition, on axiom 1 alone.   Purple text, past the dashed line: the physics built on it, Causal Composition.',ha='center',fontsize=9.5,color='#44505c')
ax.text(0,14.0,'What is in the axioms, and what is not',ha='center',fontsize=15,weight='bold',color='#1f2a36')
save_small(fig,os.path.join(HERE,'axioms_map.png'),dpi=110,bbox_inches='tight',facecolor='white')
