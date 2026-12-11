"""Figure 48: worst hand-skeleton bound over s against p: Dec 11 skeleton (hand_skeleton_output.txt, H2) vs the
steepest-crossing skeleton around the average-of-the-phase centre (gamma_steep_centre_output.txt)."""
import re, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
old=[(4,0.540),(5,0.424),(8,0.257),(20,0.092)]   # hand_skeleton_output.txt, H2
new=[(float(l.split()[0]),float(l.split()[1])) for l in open('gamma_steep_centre_output.txt') if re.match(r'\s+\d',l)]
fig,ax=plt.subplots(figsize=(6.4,4))
ax.loglog(*zip(*old),'o-',color='#888888',label='first skeleton (centre g of the average, straight ray)')
ax.loglog(*zip(*new),'o-',color='#2a6fb0',label='new skeleton (average of g, steepest crossing)')
ax.axhline(1,color='#b03a2a',lw=1,ls='--'); ax.text(4.2,1.15,'need under 1',color='#b03a2a',fontsize=9)
ax.set_xlabel('p'); ax.set_ylabel('worst hand-skeleton bound over s')
ax.set_title('Lee–Yang, p ≥ 4: the hand skeleton around the new centre')
ax.legend(fontsize=8,loc='lower left'); fig.tight_layout(); fig.savefig('figures/fig48-lee-yang-steep-centre.png',dpi=130)
