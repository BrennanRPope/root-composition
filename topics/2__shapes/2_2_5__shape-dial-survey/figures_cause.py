"""Figure 41: why each small-s centre fails (reads centre_cause_output.txt)."""
import re, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
L = open('centre_cause_output.txt').read().splitlines()
Z = [(float(m[0]), float(m[1]), float(m[2]), float(m[3])) for l in L
     for m in re.findall(r'p = ([\d.]+), a = ([\d.]+): zero of the far piece at s = ([\d.]+) ([+-][\d.]+)i', l)]
P = [(float(m[0]), float(m[1])) for l in L for m in re.findall(r'^  p = ([\d.]+): p x miss = ([\d.]+)', l)]
fig, ax = plt.subplots(1, 2, figsize=(12, 4.4))
ax[0].axhline(0, color='k', lw=1.2); ax[0].text(2.85, 0.03, 'the real line: a zero here breaks the centre', fontsize=8)
for p, a, x, y in Z:
    c = '#2b6cb0' if a == 2 else '#c05621'
    ax[0].plot(x, y, 'o', color=c, ms=7); ax[0].annotate(f'p={p}, a={a:g}', (x, y), textcoords='offset points', xytext=(6, -10), fontsize=8)
a2 = [(x, y) for p, a, x, y in Z if a == 2]
ax[0].plot([x for x, y in a2], [y for x, y in a2], '-', color='#2b6cb0', lw=1)
ax[0].set_xlabel('s (real part)'); ax[0].set_ylabel('imaginary part'); ax[0].set_ylim(-0.6, 0.3); ax[0].set_xlim(2.8, 5.4)
ax[0].set_title("Two-end centre: its radius (the far piece) has zeros,\nand they reach the real line (blue: a = 2, p rising to 3.8)", fontsize=10)
ps = [p for p, v in P]; miss = [v/p for p, v in P]
ax[1].plot(ps, miss, '^-', color='#c05621', label='corrected Gamma centre, largest miss')
q = [1.1 + 0.05*i for i in range(70)]
ax[1].plot(q, [2.27/x for x in q], '--', color='#999999', label='2.3 / p')
ax[1].axhline(1, color='k', lw=1); ax[1].set_ylim(0, 1.6); ax[1].set_xlabel('p (a = p)'); ax[1].legend(fontsize=8)
ax[1].set_title("Gamma centre: its miss is a 1/p effect, about 2.3/p,\nso it crosses the edge near p = 2.3", fontsize=10)
fig.suptitle('Two different causes: the hand-off near p = 2.5 is where two unrelated error curves cross', fontsize=11)
fig.tight_layout(); fig.savefig('figures/fig41-lee-yang-centre-cause.png', dpi=130); print('wrote figure 41')
