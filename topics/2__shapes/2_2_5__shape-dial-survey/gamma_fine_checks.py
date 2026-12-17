"""Finer s-scans behind two numbers in REPORT.md (Fable, Dec 16 2026). Numerical.
A: the new skeleton total on 240 s in [0.05, 1000] near the crossing p ~ 1.3-1.4 and at p = 2, 4.
B: the half-plane test min Re(F/C) for p close to 1 on a dense grid (s step 0.05 on [0.5, 80]), and the range of
   arg(F/C) in units of pi (inside (-1/2, 1/2) means the half-plane test passes)."""
import numpy as np, warnings, sys
warnings.simplefilter('ignore'); sys.path.insert(0,'.')
from gamma_hand_total import total
from gamma_true_distance import ratio
if __name__=='__main__':
  S=np.geomspace(0.05,1000,240)
  for p in (() if sys.argv[1:]==['B'] else (1.3,1.33,1.35,1.4,2,4)):
    R=[total(p,s)[0] for s in S]; i=int(np.argmax(R)); print('A  p=%-5g new total, worst of 240 s: %.4f at s=%.3g'%(p,R[i],S[i]),flush=True)
  if len(sys.argv)>1 and sys.argv[1]=='A': sys.exit()
  S=np.arange(0.5,80,0.05)
  for p in (1.02,1.05,1.1,1.2):
    R=np.array([ratio(p,s) for s in S]); k=int(R.real.argmin()); d=np.abs(R-1); i=int(d.argmax())
    print('B  p=%-5g min Re(F/C) = %.5f at s=%.2f   (1 - p^(1-p) = %.5f);  max|F/C-1| = %.4f at s=%.2f;  arg(F/C) stays in [%.4f, %.4f] (in units of pi)'%(p,R.real[k],S[k],1-p**(1-p),d[i],S[i],np.angle(R).min()/np.pi,np.angle(R).max()/np.pi),flush=True)
