"""Figure 45: the Kummer leash (uses kummer_leash.py's functions). Left: how far the real Lee-Yang transform turns
away from a Kummer model as Im w climbs, at the edge a = p; same-a model dashed, slope-matched model solid.
Right: the slope-matched model's largest turn against p, with the half-turn line."""
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
src = open('kummer_leash.py').read(); exec(src.split('# reliability:')[0])
Yp = np.concatenate([np.linspace(0, 50, 801), np.geomspace(50, 400, 700)[1:]]); Wp = 1j*Yp
fig, (ax, bx) = plt.subplots(1, 2, figsize=(11, 4.4), gridspec_kw={'width_ratios': [1.35, 1]})
cols = {3: '#2b6cb0', 8: '#2f855a', 20: '#c05621', 25: '#9b2c2c'}
for p, col in cols.items():
    R = ratio(p, p, A_formula(p, p), p, Wp); ax.plot(Yp, np.unwrap(np.angle(R/R[0]))/(2*np.pi), color=col, label=f'p = {p}, slope-matched')
    if p in (3, 8):
        R = ratio(p, p, p, p, Wp); ax.plot(Yp, np.unwrap(np.angle(R/R[0]))/(2*np.pi), '--', color=col, lw=1, label=f'p = {p}, same-a model')
for v in (0.5, -0.5): ax.axhline(v, color='k', lw=1)
ax.text(1.2, 0.53, 'half a turn: off the leash', fontsize=8)
ax.set_xscale('symlog', linthresh=10); ax.set_xlim(0, 400); ax.set_ylim(-1.1, 0.8); ax.set_xlabel('Im w (up the imaginary axis)')
ax.set_ylabel('turn of real / model (turns)'); ax.legend(fontsize=7, loc='lower left')
ax.set_title('Real transform against a Kummer model, edge a = p', fontsize=10)
ps = [1.05, 1.5, 2, 3, 5, 8, 13, 17, 20, 22, 23, 24, 25, 28, 30]
tv = [turn(ratio(p, p, A_formula(p, p), p, Wp)) for p in ps]
bx.plot(ps, tv, 'o-', color='#2b6cb0'); bx.axhline(0.5, color='k', lw=1); bx.axvspan(23, 25, color='#fbd38d', alpha=0.6)
bx.text(13.5, 0.55, 'crosses between p = 23 and 25', fontsize=8)
bx.set_xscale('log'); bx.set_xticks([1, 2, 3, 5, 10, 20, 30]); bx.set_xticklabels(['1', '2', '3', '5', '10', '20', '30'])
bx.set_xlabel('p (a = p)'); bx.set_ylabel('largest turn (turns)'); bx.set_ylim(0, 0.75)
bx.set_title('Slope-matched model: A = 1 + (p - 1)(a + 1)/2, B = a', fontsize=10)
fig.tight_layout(); fig.savefig('figures/fig45-lee-yang-kummer-leash.png', dpi=130); print('wrote figure 45')
