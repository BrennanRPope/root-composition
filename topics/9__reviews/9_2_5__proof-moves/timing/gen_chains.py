"""Random chains for run_timing.sh: method (grind, ac, reflect), size n, how many equations."""
import random, sys
random.seed(925)
def tree(xs):
    if len(xs)==1: return xs[0]
    s=random.randint(1,len(xs)-1)
    return f"circK k ({tree(xs[:s])}) ({tree(xs[s:])})"
method=sys.argv[1]; n=int(sys.argv[2]); reps=int(sys.argv[3])
tac={"ac":"ac_rfl","grind":"unfold circK; grind","reflect":"constructive_ac"}[method]
names=[f"x{i}" for i in range(n)]
out=["import FusedAlgebra.Foundations.Lean_9_2_5__Reflect","open CircleOp Moves.Reflect","variable {R : Type} [Lean.Grind.CommSemiring R]"]
for r in range(reps):
    a=names[:]; random.shuffle(a); b=names[:]; random.shuffle(b)
    out.append(f"example (k {' '.join(names)} : R) : {tree(a)} = {tree(b)} := by {tac}")
print("\n".join(out))
