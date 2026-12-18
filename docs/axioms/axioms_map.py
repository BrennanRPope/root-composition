"""Draws docs/axioms/axioms_map.png: the operation at the centre, what is proved from it in Lean, what is derived but only
checked numerically, the limits the axioms set (the outer ring), and, outside, what is unproven (added by hand), open, or ruled out. Rerun after any change
to docs/AXIOMS.md's lists."""
import matplotlib; matplotlib.use('Agg')
import matplotlib.pyplot as plt, numpy as np
from matplotlib.patches import Circle, Wedge
import re
# Core result headings in docs/AXIOMS.md section 2 (Dec 4, 2026 sort); drawn bold, corollaries plain.
HEADINGS_IDS = ['C01', 'C02', 'C05', 'C115', 'C117', 'C109', 'C10', 'C114', 'C28', 'C69', 'C82', 'C47', 'C108', 'C145']
HEADINGS = [f'({c})' for c in HEADINGS_IDS] + [f'({c},' for c in HEADINGS_IDS] + [f' {c})' for c in HEADINGS_IDS] + [f' {c},' for c in HEADINGS_IDS]
rings=[  # (inner radius, outer radius, colour, label, items)
 (1.6,4.0,'#2a9d6f','core theorems (Lean)',['identity,\ngrouping (C01)','lift: slopes\nmultiply (C02)','one curved dial (C03)','y = mx + b (C05)','the undo\n(C145)','order-free\nslice (C88),\none wall (C96)','speeds (C10);\nwall = light\n(C114); ruler\n(C122)','log reads\nback (C28,\nC29); no\narrow (C27)','quaternions,\nhalf turn (0.4.4)','link turn,\nsecond coil\n(4.4.29.15)','strains\ncompose\n(4.4.29.16)','held turns\nstay\n(4.4.29.18)','Fourier\n(C109)','sets\n(C117,\nC118)','number\nsystems\n(C115)']),
 (4.0,6.0,'#3d7cc9','core results, numerical only',['levels, signatures (C23)','Feynman weight\nat k = i (C61)','spin networks (C44)','one complex\ndial = 1 + 3\n(C47)','collapse as bookkeeping (C60)','frame dragging (4.2.4)','slack pull 1/r² (4.4.29.16)','sync pull 1/r²,\ntides (4.4.29.18)','space stretches\nwith clocks; light,\nMercury (C69)','price of energy\n= clock rate (C70)','graphics fluid = NS (C48)','values are\ncomplex (C82)','entanglement from\nflagged axioms (C98)','tensor product,\npartly derived (C108)']),
 (6.0,7.8,'#5b6573','limits: where the theory stops',['local k is\nonly units\n(C107)','no curvature\nfrom a dial\nby place (C13)','a dial that\npushes back:\nno arrow (C35)','no rung\ncomposes under\nboosts (C31)','halving by join,\nnot iteration\n(C20)','no braids\n(C67)','no home for\noctonions\n(C116)']),
]
outer=[('#e08a1e','unproven',['two stiffnesses (8, 1/4)','width cost (w² − 1)²','loose coil with\nno own spring','turns are value\nproducts (own zero),\nticks included\n(flagged: a pull\nis a meeting)','cells combine as\na product\n(flagged axiom; one\nzero per record,\nmeetings group,\nplacements keep all)','the sizes ħ and G (C53)','masses slow\nclocks alike',"Newton's static pull\n(frame dragging)",'Riemann hypothesis,\ntreated as proved']),
       ('#8a5cc2','open, asked',['frame sync gives\nEinstein, so Kerr\n(C80): core result?','why the i·a shift\ngives Kerr (C26)','sync form:\nrates or phases?','does sync settle\nexactly?','longer memory\n(x ≥ 3)?',"what sets the\nnet's heat?",'what sets\na mass?','where quark\ncolour comes from','derive the\nflagged axioms','append-only log (C25)']),
       ('#c94a4a','ruled out',['exponential clock\nand rulers (C79)','rate sync\nstretches (4.4.29.21)','slack curves\nspace (4.4.29.20)','clocks alone\nas gravity (γ = 0)','a shared clock\n(screens)','masses as squared\nturn counts (C89)','quark colour from\nrulers or grid (C83, C85)','quark binding from\ntwo coils (C92)','entanglement from\na shared start (C71)','long threads that\nsync (C73, C95)','plain spring net pulls','coils on links alone'])]
fig,ax=plt.subplots(figsize=(14,17.4)); ax.set_aspect('equal'); ax.axis('off'); ax.set_xlim(-11.7,11.7); ax.set_ylim(-15.0,11.9)
ax.add_patch(Circle((0,0),1.6,color='#1f2a36'))
ax.text(0,1.15,'AXIOMS',ha='center',va='center',color='#9fe0c4',fontsize=9,weight='bold')
ax.text(0,0.55,'a ∘ₖ b =\na + b + k·ab',ha='center',va='center',color='white',fontsize=12.5,weight='bold')
ax.text(0,-0.55,'own frame at each\npoint (clock + rulers);\nframes tend to agree\n\nflagged patches:\norange',ha='center',va='center',color='#9fe0c4',fontsize=8)
for r0,r1,col,lab,items in rings:
    ax.add_patch(Wedge((0,0),r1,0,360,width=r1-r0,color=col,alpha=0.18))
    ax.add_patch(Circle((0,0),r1,fill=False,color=col,lw=1.5))
    n=len(items)
    for i,t in enumerate(items):
        a=np.pi/2-2*np.pi*((i if r0>=6.0 else i+0.5))/n; rr=(r0+r1)/2+(0.25 if 1.6<r0<6.0 else 0.15 if r0<6.0 else 0.0)
        if r0<1.7: rr=2.45 if i%2==0 else 3.35  # stagger the crowded inner ring so labels don't overlap
        x,y=rr*np.cos(a),rr*np.sin(a); rot=np.degrees(a)-90 if y<0 else np.degrees(a)-90+180
        rot=(np.degrees(a)+90)%180-90 if False else 0
        head=r0<6.0 and any(c in t.replace('\n',' ') for c in HEADINGS)
        ax.text(x,y,t if '\n' in t else t.replace(' (','\n('),ha='center',va='center',fontsize=8.4 if r0<1.7 else 9.5,color='#1f2a36',wrap=True,weight='bold' if head else 'normal')
# outer marks as three arcs of boxes
angles={'unproven':(165,15),'open, asked':(-12,-168),'ruled out':(-92,-186)}
for col,lab,items in outer:
    a0,a1=angles[lab]; n=len(items)
    if lab!='ruled out': ax.add_patch(Wedge((0,0),8.0,min(a0,a1),max(a0,a1),width=0.12,color=col))
    for i,t in enumerate(items):
        a=np.radians(a0+(a1-a0)*(i+0.5)/n); R=(9.0 if i%2==0 else 10.1) if lab=='unproven' else (9.4 if i%2==0 else 10.4); x,y=R*np.cos(a),R*np.sin(a)
        if lab=='ruled out': x,y=-7.6+3.8*(i%5),-11.8-1.15*(i//5)  # a grid below the circle: rows of five
        ax.text(x,y,t,ha='center',va='center',fontsize=9,color='#1f2a36',bbox=dict(boxstyle='round,pad=0.35',fc='white',ec=col,lw=1.6))
    am=np.radians((a0+a1)/2); lx,ly={'unproven':(11.0*np.cos(am),11.0*np.sin(am)),'open, asked':(10.5,-0.75),'ruled out':(-7.6,-10.95)}[lab]
    ax.text(lx,ly,lab,ha='center',va='center',fontsize=12,color=col,weight='bold')
for r0,r1,col,lab,items in rings:
    pass
ax.text(0,-14.85,'Bold: a core result heading; plain: a corollary.   Green: proved in Lean.   Blue: checked numerically.   Grey ring: limits, where the theory stops.   Orange: added by hand (unproven).   Purple: open, waiting.   Red: tried and ruled out.',ha='center',fontsize=9.5,color='#44505c')
ax.text(0,11.65,'What is in the axioms, and what is not (Dec 4, 2026)',ha='center',fontsize=15,weight='bold',color='#1f2a36')
plt.savefig('axioms_map.png',dpi=110,bbox_inches='tight',facecolor='white')
