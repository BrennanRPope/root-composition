"""Figure 42: the three splits against p (reads small_s_centres_output.txt and rotate_split_output.txt)."""
import re, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
A = [l for l in open('small_s_centres_output.txt') if l.strip().startswith('p =')]
st, gc = [], []
for l in A:
    n = [float(x) for x in re.findall(r'[\d.]+', l)]
    if n[0] < 4: st.append((n[0], n[1]))
    gc.append((n[0], n[3]))
rot = []
for l in open('rotate_split_output.txt'):
    m = re.match(r'\s+p = ([\d.]+)\s+a = ([\d.]+)\s+largest \|corner/rest\| = ([\d.]+)', l)
    if m and float(m.group(1)) == float(m.group(2)): rot.append((float(m.group(1)), min(float(m.group(3)), 3.5)))
fig, ax = plt.subplots(figsize=(8.5, 4.6))
ax.plot(*zip(*st), 'o-', color='#2b6cb0', label='paths meet at infinity (straight split)')
ax.plot(*zip(*rot), 'D-', color='#2f855a', label='paths meet at the complex corner e^(2πi/p)')
ax.plot(*zip(*gc), '^-', color='#c05621', label='corrected Gamma centre (the p = ∞ shape)')
ax.axhline(1, color='k', lw=1); ax.axvline(2, color='#666', ls=':', lw=1)
ax.text(2.03, 2.6, 'p = 2: the complex corner\nreaches the real line', fontsize=8)
ax.text(17, 1.6, 'toward p = ∞ the\n1/p turn vanishes', fontsize=8)
ax.set_xscale('log'); ax.set_xticks([1.2, 1.5, 2, 3, 4, 6, 10, 20, 30]); ax.set_xticklabels(['1.2', '1.5', '2', '3', '4', '6', '10', '20', '30'])
ax.set_ylim(0, 3.6); ax.set_xlabel('p (a = p; past the first half-turn)'); ax.set_ylabel('farthest the dot gets from the centre')
ax.legend(fontsize=8, loc='upper center'); ax.set_title('Meeting at the complex corner covers the middle with room; each end of p has its own named limit', fontsize=10)
fig.tight_layout(); fig.savefig('figures/fig42-lee-yang-corner-meet.png', dpi=130); print('wrote figure 42')
