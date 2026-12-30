"""Checks for 4.1.7.10: how big the theorem's leftover is, the three measurements, and every rival. Plain Python, no libraries.
It ends as a failure if a line is missed, a leftover is too big, a forecast is not the paper's, a reading falls elsewhere than the page says, or a rival isn't caught where the page says so.
The count's way-round part is 2 x spin x area / c^2 (way_round_part_near_twice_spin_times_area, in Lean). Nothing is adjusted."""
from math import *
c=299792458.0; w=7.2921150e-5; h=6.62607015e-34; mn=1.67492750e-27; R=6378137.0
ok=lambda b:"PASS" if b else "MISS"
print("PART 1. How big the theorem's leftover is, as a share of 2 x spin x area / c^2")
print("  Lean: leftover = (a - 1) + (spread + bend x a) x (area swept / area). a and the spread follow from the speeds, and from how little")
print("  forth and back differ on a leg (even_pace_of_even_speed). Put in from the devices: v^2 = the part of the speed squared that is the same both ways, between two bounds along the road.")
print("  The difference of forth and back is worked out here, not in Lean, from the exact line for one leg: at most 2 x rim speed x ground speed / c^2, over 1 - most.")
from fractions import Fraction as F
small=[]                       # each leftover against its window
# (back - forth)(back + forth) = 4 q sine (twice the triangle) <= 2 q way time^2, with way = 2 x rim speed x ground speed: the sine is at most spin x time, twice the triangle at most rim x ground speed x time.
# (back + forth)^2 >= 2 (1 - most) time^2, since with (back - forth)^2, which is no more, it makes 4 (time^2 - q x sameBothWays). So (back - forth)/(back + forth) <= q way/(1 - most), and `apart` is its square.
def pace(lo,hi,way):           # low and high as the theorem asks for them, checked in exact fractions
    lo,hi=F(lo),F(hi); ap=(F(way)/F(c)**2/(1-hi))**2; low=1+lo/2; high=1+hi/2+hi*hi+ap; assert low*low*(1-lo)<=1 and 1+ap<=high*high*(1-hi); return (low+high)/2-1,(high-low)/2
for n,v2lo,v2hi,way,leg,ratio,win in (
   ("clocks: 0 to 280 m/s over the ground, rim 300 to 465 m/s, legs of a minute, once round",300**2,465**2+280**2,2*465*280,60,1.0,.24),
   ("neutron: 3135 m/s, the same on both roads; 5000 km from the axis, sides 3.5 and 2.5 cm; legs of a microsecond",3135**2+(w*5.0e6)**2,3135**2+(w*(5.0e6+.09))**2+2*9.8*.09,2*3135*w*(5.0e6+.09),1e-6,(5.0e6*(.035+.0253))/(8.864e-4),.05),
   ("atoms: 0 to 5 m/s; 4200 km from the axis, 1.4 m each road; legs of a microsecond",(w*4.2e6)**2,(w*(4.2e6+2))**2+25,2*5*w*(4.2e6+2),1e-6,(4.2e6*2.8)/(11e-4),1.2e-4)):
    a1,sp=pace(v2lo/c**2,v2hi/c**2,way); bend=(w*leg)**2/4; coarse=v2hi/c**2*1.01+way/c**2
    small.append(float(a1)+(float(sp)+bend)*ratio<=win/10)
    print(f"  {n}:"); print(f"    {float(a1):.0e} + ({float(sp):.0e} + {bend:.0e}) x {ratio:.0e} = {float(a1)+(float(sp)+bend)*ratio:.0e}, against a window of {win}.  By slowness alone (even_pace_of_slow_leg): {(coarse+bend)*ratio:.0e}")
print("\nPART 2. The three measurements\nLINE 1. Clocks: west minus east, less height's share, over the count's for the flights (window 0.76 to 1.24)")
r1=((273+59)-(179-144))/(96+184); L1=.76<=r1<=1.24; print(f"  {r1:.3f}  {ok(L1)}")
print("LINE 2. Neutron: 94.6 degrees over the count's (window 0.95 to 1.05)")
g=2*w*8.864e-4*sin(radians(51.37))/c**2*(mn*c*c/h)*360; r2=94.6/g; L2=.95<=r2<=1.05; print(f"  count {g:.2f} degrees (paper 91.92); {r2:.3f}  {ok(L2)}"); small.append(abs(g-91.92)<=.05*91.92/10)
others=[(v,v/g) for v in (96.8,104.4)]; small.append([round(x,3) for _,x in others]==[1.053,1.136] and all(x>1.05 for _,x in others))
print("  not judged, the paper's two earlier readings: "+", ".join(f"{v} degrees, {x:.3f}, {'inside' if .95<=x<=1.05 else 'OUTSIDE'} the window" for v,x in others))
print("LINE 3. Atoms: both axes within 0.027 radians")
A=((221.572,221.5702),(221.545,221.5574)); L3=all(abs(m-t)<=.027 for m,t in A); print("  "+", ".join(f"{m-t:+.4f}" for m,t in A)+f"  {ok(L3)}")
k=14743247.08; T=.4000020; gr=9.809279; lat=radians(48.83587)
print("  the forecast itself, worked out here from 2 x spin x area / c^2 x (m c^2/h), area = (T^3/4)(hbar/m) k g:")
for n,th in (("X",4.0750),("Y",4.1251)):
    f=T**3/2*k*gr*cos(radians(th))*w*cos(lat); paper=A[0][1] if n=="X" else A[1][1]; small.append(abs(f-paper)<=.027/10)
    print(f"    {n}: {f:.4f} (paper {paper})")
print("\nPART 3. Rivals: what each gives, as a share of the count's, on each line")
sun=(2*pi/86400)/w
rivals=[("No spin effect (speed over the ground)",0,0,0),("Half",.5,.5,.5),("Twice",2,2,2),("A slope by place only",0,0,0),("Old time, new waves",0,1,1),("Clocks right, arrow deaf to spin",1,0,0),("Spin against the Sun",sun,sun,sun),("One true now, at rest against the stars",1,1,1)]
# what the page's table and picture say: T gets through that line, c is caught (clocks, neutron, atoms)
said=["ccc","ccc","ccc","ccc","cTT","Tcc","TTc","TTT"]; seen=[]
void=False
for n,a,b,d in rivals:
    # a rival that gives the share x of the count: the measured number over the rival's own number has to sit in the window
    c1=abs(r1-a)<=.24; c2=b>0 and .95<=94.6/(b*g)<=1.05; c3=all(abs(m-d*t)<=.027 for m,t in A)
    seen.append("".join("T" if x else "c" for x in (c1,c2,c3))); through=c1 and c2 and c3; last=n.startswith("One true"); void|=through and not last
    print(f"  {n:42s} clocks {'through' if c1 else 'caught':8s} neutron {'through' if c2 else 'caught':8s} atoms {'through' if c3 else 'caught':8s} -> {'GETS THROUGH (said beforehand: nothing here can stop it)' if last and through else 'gets through: VOID' if through else 'turned away'}")
print(f"\nLines 1 to 3: {'all met' if L1 and L2 and L3 else 'MISSED'}. Void: {'YES' if void else 'no'}.")
good=L1 and L2 and L3 and not void and all(small) and seen==said
print(f"Leftovers and forecasts a tenth of their windows or less, earlier readings where the page says: {'yes' if all(small) else 'NO'}. Rivals caught where the page says: {'yes' if seen==said else 'NO'}.")
print("all pass" if good else "SOME FAIL"); raise SystemExit(0 if good else 1)
