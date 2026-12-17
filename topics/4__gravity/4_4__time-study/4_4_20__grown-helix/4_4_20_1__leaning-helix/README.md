**Tree [4.4.20.1-S](../../../../../docs/TREE.md)** · solid · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.20 the grown helix](../README.md)

# A leaning helix: is a particle's speed the tilt of its clock?

> Brennan, Dec 4, 2026, 03:46 UTC: "I wonder if the helix rotation is really the path a particle took and particles
> are rotating, but not always perpendicular to the flow of time." Told that a tilt could be speed, with a limit where
> the turn lies flat along time, at 03:48: "Have it checked". On the open question this left, at 04:52: "Check the
> wall". On the open question that left, on a call at 06:24, his picture of a spin axis that can point any way (a
> propeller, a rolling wheel, a Frisbee), and "Yes" to checking it against the lean. At 06:29: "imagine all particles
> kind of have this sphere of influence, and then the writers what writes its place in time is not always right in the
> center." At 06:30: "It might be a center of mass, perhaps." At 06:33, on light: "the little loops can't go faster
> than light. So then it just becomes a propeller. So that's why light is light", and "Yes" to checking it. At 06:34:
> "I'd be interested to see if... the off-centeredness might be due to the shape... the underlying shape of
> particles. And if those are quantized in any way." At 06:41, "Yes" to trying to prove why the writer always moves at
> light speed, in three steps: the log's front moves one cell per tick, that is the wall's speed in the same units, and
> a writer can't get ahead of the front or fall behind it.

## The result first

**Yes, if the whole helix leans and the lean is hyperbolic.** A particle whose clock helix leans away from the frame's
time direction drifts through space, and the lean is its speed. Only a hyperbolic lean (the kind with a² − b² = 1)
gives what we see: every speed below one limit, moving clocks running slow, and speeds that combine as
(u + v)/(1 + uv). A circular lean, the way axiom 6's turns turn, has no speed limit and makes moving clocks run fast,
so it can't be the lean. And the leaning clock's own turning, read from the frame, is a wave across space with
frequency and wavenumber on the mass shell: de Broglie's matter wave falls out. All of this is known physics
(relativity, de Broglie 1924); what is ours is reading it as the time helix leaning. Proved in Lean on rationals:
[`Lean_4_4_20_1__LeaningHelix.lean`](../../../../../lean-library/FusedAlgebra/Topics/Lean_4_4_20_1__LeaningHelix.lean).

**And the operation's own wall is that lean's light speed** (finding 5). Read the operation's lift as the Doppler
factor squared, as [4.1.1](../../../4_1_1__relativity/README.md) did on Nov 25: then composing is
velocity addition, the lean is hyperbolic, and the wall is exactly where the speed reaches light and the moving clock
stops. On the real line the operation can only lean hyperbolically; a circle can't be kept. Two catches: the wall is
light going one way only (the other way sits at infinity, which the operation never reaches either), and across the
wall speeds pass light. A core result since Dec 4, 05:01 (Brennan: "Add to core"), claim C114.

**And the spin axis can point any way** (finding 6). A spin axis along the motion (a propeller) traces a clean helix;
across it (a wheel, a Frisbee) traces loops, cusps or waves; any angle in between blends the two. That is Brennan's
picture, and it holds. It also answers why a particle needs both a circular turn and a hyperbolic lean: one form,
t² − x² − y² − z², with one minus sign, is kept by both, turning in circles between two space directions and leaning
hyperbolically between time and space. A propeller's turn and lean commute (one complex value of the operation
carries both: its size is the lean, its angle the turn); a wheel's don't, so order matters there.

**What makes the shapes is the writer sitting off the centre** (finding 7). A writer at the centre traces a straight
line whatever the turn; set it off by R and the turn shows: waves inside the rolling radius (travel speed over turn
rate), cusps at it, loops beyond. This is known: it is zitterbewegung, where the electron's charge circles its centre
of mass at light speed, offset by half its reduced Compton wavelength. With the rim at light speed, the writer itself
always moves at light and a crosswise axis always loops. And Brennan's guess that the off-centre point is the centre
of mass is right in a precise, known sense: a spinning body's centre of mass depends on who is looking, sliding
sideways by v·S/(Mc²) when seen moving across its spin, never past a disc of radius S/(Mc). For spin ħ/2 that rim is
exactly zitterbewegung's offset ħ/(2mc), so the offset is set by spin over mass, with nothing to tune.

**And light can only be a propeller** (finding 8). At rest a spin axis can point any way; at light speed only a turn
about the direction of motion leaves the motion as it is, and a writer turning off the centre would pass light,
whatever its axis. So at the wall the offset shrinks to zero and the turn survives only as a twist about the
direction of travel, along it or against it: light's two helicities. A writer that always moves at light splits its
speed between travel and turning, and the turning share is the moving clock's rate: all turning at rest (the rim at
light speed), none left at the wall.

**The shape doesn't set the offset, but it has to hold it** (finding 9). Spin and mass set the offset, S/(Mc); the
shape only caps it: any body turning with no part past light is at least as wide as its spin disc, and the writer
sits right on the edge only for a thin ring whose rim moves at light speed (zitterbewegung's picture is that extreme
shape). Measured in each particle's own Compton length ħ/(Mc), the offset comes in half steps because spin does; in
metres it doesn't, since masses aren't in steps. For the soup knot (4.4.29.37) the fit runs the other way: its mass
times its size is set by the twist strength alone, so the spin disc fitting inside puts a floor under that free knob.
Closing the shape gives the steps: a whole turn of the field gives whole spins, and a knot with an odd count is
allowed to take the half step, though nothing here forces it to.

**Why the writer moves at light speed: two of three steps hold** (finding 10). The operation's self-writing log has a
front that moves exactly one cell per tick, with or without mass, and that front is exactly the wall's light speed
once a lift is read off the log's own two signal directions. Nothing can get ahead of the front. But with mass, the
log leaves content behind the front, so "the writer never falls behind" holds only if the writer is read as a zigzag
that always moves at light speed and turns back and forth (Feynman's checkerboard). That reading fits everything
(its lift is the ratio of its right and left times, its clock is their product), but the operation doesn't force it.

**Closing that gap meant changing the mass rule** (finding 11). The log's old mass rule can never be a light-speed
zigzag: its mass term is a step that stays put. A rule that weights the two neighbours by cos θ instead is exactly a
zigzag, and it needs the zigzag to turn by the circle's turn (cos θ, i·sin θ); with a real turn there is no ordinary
mass.

**With whole-number powers only, mass comes with an arrow** (finding 12). If nothing may grow, whole numbers allow only
a zigzag that never turns (massless) or one that turns every tick (it stands still): no mass in between. If the whole
log may grow by a steady whole factor each tick, a mass is possible in whole numbers: keep weight 3 and turn weight 4i
give a zigzag with cos θ = 3/5 once the growth of 5 per tick is divided out. That rule runs forward in whole numbers
but needs roots to run back, so it has a direction in time built in.

**The growth is only a change of units, one the operation makes forward only** (finding 13). Nothing compared within a
tick sees the growth; it is the log's own change of units, scaling by 5, which on values is composing each value with
itself five times. The operation builds that, but undoing it needs fifth roots, so the units drift one way.

**With no grid the writer still moves at light speed, and the zigzag turns out to be a circle seen edge-on** (finding
14). In open space, in any direction, a measured speed is always light speed, and asking for that forces the turn mass
makes to be a circle. On a line there is no room to circle, so the same turn shows as the sharp flips of the zigzag.

**In the plane the turning arrays can be built from the operation's own turns and their undo** (finding 15). A speed
is a flip, a turn done after an undo; mass is the quarter turn, which is two flips in a row. With those pieces alone the
rule comes out as the wave rule with a mass gap.

**Full space works too, from two copies of the plane joined** (finding 16). Three speed flips and one mass turn, each
a plane flip or turn inside the copies joined with a sign, a swap or a quarter turn across them, give light speed along
every direction of space and the wave rule with a mass gap. One plane alone can't hold it.

**Two copies is forced in size, and by known math in form** (finding 17). One, two or three real parts can't carry a
mass turn with light speed every way (Lean), so four, two planes, is the smallest. Known algebra then says every
working system is that four-part block, relabeled, or several copies of it. On Dec 4 this became 4.4.20's mass rule
(Brennan: "Swap it"), the old one kept there as a miss.

**Grainy steps can give an average that is smooth all the way down, but only if where the grains fall is averaged
too** (finding 18). On the built light-speed writer in 1+1, a fixed grid's average over paths stays half empty below
its grain and is smooth only as the grain shrinks. If the mass turns happen only at random ticks, the average over
where the ticks fall is exactly the smooth rule at every grain size (known: Kac's random-clock picture of Dirac's rule).
Grains fixed in space get there only as they shrink. What comes out smooth is the averaged amplitude; each single
placement's probabilities stay lumpy. Axiom 6's note now points here (Brennan: "Yes", 19:57).

**The join is the only one: every working system holds the standard one** (finding 19, Lean). Any four maps of four
real parts that work as three light-speed flips and a mass turn carry the same standard system, a fixed set of signed
swaps, placed faithfully. That this copy fills all four parts is rank–nullity, cited.

**The off-centre spin is where the quantum shows, and averaging grainy steps is what makes it quantum** (finding 21).
Inside the built four-part rule the writer always moves at light speed and sits a fixed ħ/(2mc) off its centre,
going round it at twice the clock rate; that circle carries spin ½, and read as a current loop it gives the
electron's g = 2 (proved in Lean; the loop reading is borrowed). Average the same grainy light-speed steps two ways:
with the operation's quarter turn at each grain, the average keeps the circle and keeps sums of squares, the quantum
pattern; with plain reversals it coasts ħ/(2mc) and stops, ordinary spreading. In motion the light-speed budget
splits, (travel)² + (turning)² = 1, so the propeller shrinks and stops turning as it nears the wall.

## What was found

1. **The helix must lean, not just its circle.** If only the plane of the turn tilts while the helix still climbs
   along time, each coil wobbles in time and comes back to the same place: no drift. Motion needs the climb itself to
   lean, so the helix's axis is the particle's path. (A closed circle returns to its start; no Lean needed.)
2. **A circular lean has no speed limit and fast clocks** (`circ_speed_unbounded`, `circ_clock_fast`). Leaning the
   time direction by a circular turn, (a, b) with a² + b² = r², gives speed b / a past any bound (whole-number points
   (2n, n² − 1, n² + 1)), and the frame's time per tick of the moving clock is a / r < 1: moving clocks would run fast.
   Lying flat along time is infinite speed, not a limit.
3. **A hyperbolic lean has both** (`hyper_speed_below_one`, `hyper_clock_slow`, `hyper_compose`). With a² − b² = 1,
   the speed b / a stays below 1, a moving clock takes a ≥ 1 frame ticks per tick of its own (time dilation, a = γ),
   and two leans compose by multiplying and stay hyperbolic, which is relativity's velocity addition. The limit is
   approached, never reached: the hyperbola never lies flat along its asymptote.
4. **The leaning clock is a matter wave** (`tilted_phase`, `mass_shell`). A clock turning at rate w along its own
   time τ = a·t − b·x, read in the frame, turns at frequency w·a and, at one moment, varies across space with
   wavenumber w·b. These are energy and momentum (w·γ and w·γ·v), and (w·a)² − (w·b)² = w²: the mass shell.
   Brennan's earlier split between the angle (which can come back round) and the climb (which can't) is what makes
   this work: the angle is the wave, the climb is the clock.

5. **The wall is the lean's light speed** (section D, `Wall`). Take an element of the circle operation with lift
   s = 1 + d. Reading s as the Doppler factor squared, the speed is v = (s − 1)/(s + 1), and composing elements
   multiplies lifts, which is velocity addition (`Relativity.dop_vel`, 4.1.1). Then:
   - v = −1, light, exactly at the wall s = 0 (`light_iff_wall`); below light exactly when s > 0
     (`below_light_iff`); past light when s < 0 (`past_wall`).
   - The lean is hyperbolic: a² = (s + 1)²/(4s), b² = (s − 1)²/(4s), a² − b² = 1 (`lean_hyperbola`), with a = γ.
   - Near the wall the moving clock's rate, 1/a, goes to zero (`clock_stops_near_wall`): the lean lies flat along the
     light cone and the clock stops, exactly at the wall and nowhere before it.
   - The undo s ↦ 1/s reverses the speed (`undo_flips`), so the other light speed is at s = ∞. Neither edge is
     reached by composing elements: the wall is absorbing (light plus anything is light), and no finite product of
     nonzero lifts is zero or infinite.
   - The operation can't make a circular lean on the real line (`forced_hyperbola`): a lean that stretches one
     light-cone axis by s and shrinks the other by 1/s keeps no circle, only the hyperbola. So the circular turns of
     axiom 6 need the complex values of axiom 7; the real operation leans only hyperbolically.

   What this does not fix: the reading "lift = Doppler factor squared" is a choice of ruler. Any smooth way to turn
   the lift's multiplication into a lean is this one up to units (speed as tanh of a multiple of ln s), and in every
   one the wall s = 0 is light, since ln s runs to −∞ there. The value of c stays a choice of units (H9).

6. **A spin axis at any angle** (section E, `Spin`; [`spin_axis.py`](spin_axis.py), output in
   [`spin_axis_output.txt`](spin_axis_output.txt)). A point circles in the particle's own frame around an axis
   tilted from the direction of motion, and the particle moves by the hyperbolic lean.
   - **Propeller** (axis along the motion): the turn and the lean commute (`propeller_commutes`), and the point traces
     a clean helix, turning more slowly as seen from outside (time dilation).
   - **Wheel or Frisbee** (axis across): they don't commute (`wheel_fails`), and the point traces a trochoid. It loops
     only while the rim's share along the motion, R·w·sin(tilt), outruns the travel speed, makes cusps (a cycloid)
     when the two are equal, and is only wavy beyond (`loops_iff`). The rim can't pass light, so a particle moving
     near light traces waves, not loops.
   - **In between:** the share of the orbit along the motion grows as sin(tilt), so the shapes blend.
   - **Why both:** the lean keeps t² − x² − y² − z² (`boost_keeps`) and so does a turn (`turn_keeps`). Between two
     space directions the form has the same sign twice, so what keeps it is a circle; between time and space the signs
     differ, so it is a hyperbola. One form with one minus sign holds both. In the operation's terms, a complex lift's
     size multiplies like the lean (`lift_sizes_multiply`, C114) while its unit part stays a turn
     (`turns_stay_turns`): one complex value is a lean along an axis and a turn about the same axis, the propeller.
     A tilted axis needs two values that don't commute: the order-mattering core (0.4.4), not one dial.

7. **The writer off the centre** (Brennan, 06:29: "the writers what writes its place in time is not always right in
   the center"). The point that traces the shapes in finding 6 is a writer set R off the particle's centre.
   - **At the centre** the turn can't show (`centre_writer_ignores_turn`): the path is the centre's straight leaning
     line, and the turn stays internal, a phase only.
   - **Off the centre**, with a crosswise axis, the path is a trochoid: waves while R is inside the rolling radius
     v / w (travel speed over turn rate), cusps at it, loops beyond (`loops_iff` with c = R·w·sin(tilt); figure,
     bottom row). So the offset does real work: it is what turns the internal turn into a shape in space.
   - **Known match: zitterbewegung.** Schrödinger (1930) found the free electron's position trembling at frequency
     2mc²/ħ with amplitude ħ/(2mc); Hestenes (1990) read it as the charge circling the centre of mass on a helix
     whose rim moves at light speed (R·w = ħ/(2mc) · 2mc²/ħ = c). With the rim at light speed the writer moves at
     light in every frame (`light_writer_stays_light`) and, with a crosswise axis, always loops
     (`light_rim_always_loops`). The frequency is twice finding 4's clock rate mc²/ħ, which nothing here explains.
   - **The centre of mass** (Brennan, 06:30: "It might be a center of mass, perhaps"). A spinning body has no single
     centre of mass: where its energy is centred depends on the frame. Seen leaning at speed v across its spin S, the
     centre of energy sits v·S/M off the rest-frame centre (`moller_shift`, from how angular momentum transforms
     under the lean), and at every speed below light it stays inside a disc of radius S/M, S/(Mc) in ordinary units
     (`moller_inside`). This is Møller's result (1949), and S/(Mc) is the smallest a spinning body can be. For an
     electron, S = ħ/2 makes the disc's rim ħ/(2mc): exactly zitterbewegung's offset. So the off-centre writer sits
     where the centre of mass would be seen from a frame moving at light speed across the spin, on the rim. Along
     the spin (the propeller) there is no shift at all, matching finding 6's clean helix. What it buys: the offset is
     spin over mass, not a free number.
   - **A miss on the way:** a first numerical try, a ring of free points spinning and moving, gave a shift 5 to 15%
     off v·S/M. A ring of free points isn't a closed body (nothing holds it together, and the holding stresses carry
     energy too), so its points alone don't follow the rule; the exact result comes from the body's total angular
     momentum, which Lean checks.
   - **What it doesn't settle:** why the rim is at light speed, why the spin is ħ/2, and whether the writer of the
     operation's log (4.4.19, 4.4.20) is this point. Those are readings, not proved. (Finding 21
     derives the rim at light speed, the spin ½ and the doubled rate from the built rule; the log question stays.)

   ![A point on a spinning, moving particle. Top: axis along the motion gives a helix, a tilted or crosswise axis gives looping paths. Bottom: a crosswise axis with the writer set off the centre: at the centre a straight line, inside the rolling radius waves, at it cusps, beyond it loops](figures/la1_spin_axis.png)

8. **At the wall, light is a propeller** (Brennan, 06:33: "that's why light is light").
   - At rest every turn keeps the motion (`rest_any_axis`), so the spin axis can point any way. At light speed a
     turn about the motion keeps it (`light_keeps_along`) and a turn across it swings the motion itself
     (`light_moved_across`). This is the known little-group fact: a massless particle's spin points only along or
     against its motion, its two helicities (Wigner 1939).
   - His mechanism holds and is stricter than he said: if the centre moves at light speed, a writer turning off the
     centre would pass light at some point of its turn, whatever the axis, propeller included
     (`wall_writer_centred`). So at the wall the offset is zero and the helix collapses to a straight light-speed
     line; the propeller survives only as a twist about the line (a phase), not a visible corkscrew.
   - **The rim question, tied:** a writer that always moves at light splits its speed between travel v and turning,
     and the turning share squared, 1 − v², is the moving clock's rate squared (`turning_share_is_clock`). At rest all
     of it turns: the rim at light speed of finding 7. At the wall none is left: finding 8. So "why does the rim move
     at light speed" becomes "why does the writer always move at light speed", and the operation's self-writing log
     (4.4.20, H10 and H11) already has its write front moving at exactly the write speed. That is a reading, not a
     proof.
   - **Caught:** a massless particle has no rest frame and no sharp position (Newton and Wigner 1949); the centre-of-
     mass disc of finding 7, radius S/(Mc), grows without bound as the mass goes to zero. So "the offset is zero at
     the wall" is about the writer's motion, not a claim that light has a sharp centre.

9. **Does the shape set the offset, and is it quantized?** (Brennan, 06:34; section G, `Shape`.)
   - **The offset in steps, corrected.** The offset is spin over mass times c, S/(Mc), not spin over mass. With spin
     in half steps of ħ (taken, not derived), it is a half-whole number of the particle's own Compton length ħ/(Mc):
     half of it for the electron, a whole one for a spin-one particle. Masses aren't in steps here, so offsets in
     metres aren't.
   - **The shape holds the disc.** A body of mass M and outer radius R, turning at rate w with no part past light
     (R·w ≤ c) and moment of inertia at most M·R², has spin at most M·R·c (`disc_inside`), so its spin disc
     S/(Mc) fits inside it: Møller's minimum size for a spinning body. The writer sits on the very edge exactly when
     all the mass is at the rim and the rim moves at light speed (`edge_iff`). So the shape doesn't choose the offset;
     it bounds it, and the light-speed ring of finding 7 is the one shape where the two agree.
   - **The soup knot, run backwards.** A knot held by a stretch cost A·L and a twist cost B/L (Derrick's balance,
     4.4.29.37) has mass times size 2B, set by the twist strength alone (`mass_times_size`). So spin's disc fitting
     inside gives a floor, S·c ≤ 2B (`twist_floor`). With the saved charge-one knot (energy 279.6 and radius about 1.2
     in the soup page's units, k₂ = k₄ = 1), mass times size is about 340 k₄/c, so spin ħ/2 needs k₄ of at least about
     ħc/700. That turns the free knob into a bounded one, weakly: a thick knot with tails is far from the thin ring
     that would pin it, and where its edge lies is a judgement call.
   - **Steps from closing the shape.** As on the whirl page (4.4.29.19): a whole turn of the field (a whirl) gives
     whole spins, and a knot with an odd count may take a half step, because turning it once round is a loop that
     can't be shrunk away while turning it twice can (Finkelstein and Rubinstein 1968; for knots of this kind,
     Krusch and Speight 2006). The topology allows the half; nothing in the operation yet forces a given knot to take
     it, so why spin ½ stays open.
   - **Caught:** if the writer had to sit on the knot's edge, the offset would fix the twist strength in units of ħ,
     removing the forced fit. It can't: the knot isn't a thin light-speed ring, so the edge rule gives only the floor.

10. **Why the writer always moves at light speed** (Brennan, 06:41; section H, `Front`). Three steps.
    - **Step 1, the front: proved.** In the operation's self-writing log (4.4.20, H11 and H12), written in logarithms
      of the lifts, with or without a mass term, a change in one cell is zero more than n cells away after n rows and
      exactly its full size at both edges (`cone_and_edge`). So the front moves exactly one cell per row, never
      slower, and carries the change whole. This closes a gap 4.4.20 kept open (that a change actually reaches the
      cone's edge), and the mass term doesn't touch the front.
    - **Step 2, same units: proved, with one reading.** Read a lift as the ratio of the log's two signal coordinates,
      s = (t + i)/(t − i) for a path that reaches cell i at row t: the wall's own speed formula then gives exactly
      i / t, cells per row (`same_units`), and the wall s = 0 is the log's front i = −t (`front_is_wall`). That
      reading isn't a free choice of units: the log's solutions are one signal each way along those two coordinates
      (4.4.20, `waves_solve`), and the operation's lifts act by stretching one and shrinking the other (finding 5's
      `forced_hyperbola`). Swapping space and time is s ↦ −s on lifts (`swap_is_neg`), and the only lift it leaves
      alone is the wall (`swap_fixes_only_wall`): the wall is the one speed space and time agree on, as the front is
      in the log, whose rule reads the same with space and time swapped.
    - **Step 3, the writer on the front: half proved.** Nothing gets ahead of the front (step 1; 4.4.20's
      `light_cone`). But the log with mass leaves content behind the front: two rows on, a change leaves −μ times
      itself at its centre, where the massless log leaves nothing (`mass_stays_behind`). So "a particle's writer can
      never fall behind" isn't true of what the log writes. It holds if the writer is read as a zigzag that only ever
      moves at light speed, R rows right and L rows left: then its lift is R/L, its mean speed is (R − L)/(R + L) by
      the wall's own formula (`zigzag_speed`), and its clock rate squared is 4RL/(R + L)², the product of its shares
      in the two light directions (`zigzag_clock`). That is Feynman's checkerboard, already on main as
      [3.1.2](../../../../3__quantum/3_1__why-i/3_1_2__checkerboard/README.md), where such paths give the Dirac
      equation and the mass is the rate of turning back.
    - **What's missing:** a proof that the log's mass rule *is* a zigzag of light-speed hops. It isn't exactly: the
      checkerboard's grid equation weights the neighbours by the chance of not turning, while the log subtracts the
      cell's own entry, so they are two grid versions of the same wave equation that agree only without mass. Closing
      that gap (or finding a log rule that is a checkerboard exactly) is what would turn the reading into a proof.
11. **Closing the gap** (asked on, 06:50; section I, `Zigzag`).
    - **The old mass rule can't be a zigzag.** Every channel of a light-speed zigzag (keep direction with weight a,
      turn with weight b, one cell per tick) obeys "next entry plus the entry two rows back equals a times the two
      neighbours" exactly when a² − b² = 1 (`channel_rule`, `channel_rule_left`). Any rule of that shape keeps a
      change on the light-speed lattice, one parity of cells per row (`parity`). The log's mass rule breaks that parity
      two rows on (`log_mass_not_zigzag`), because its mass term feeds a cell from itself in the same row: a step that
      stays put, slower than light. So no zigzag, however it turns, reproduces it.
    - **A mass rule that is exactly a zigzag.** Replace "subtract μ times the cell's own entry" with "weight the two
      neighbours by a": ℓ(t+1) + ℓ(t−1) = a·(ℓ(i−1) + ℓ(i+1)). It is time-reversible like the log, its front still
      moves one cell per tick, and every channel of a zigzag obeys it, so on it "the writer never falls behind" holds:
      every piece moves at light speed and the mass is how often it turns back.
    - **The turn has to be the circle's.** The condition a² − b² = 1 with a = cos θ and b = i·sin θ is cos² + sin² = 1
      (`circle_turn_fits`): the turn of axiom 6. With a real turn weight, a² = 1 + b² > 1 (`real_turn_grows`), so a
      field the same everywhere grows instead of turning: no ordinary mass. The lean (hyperbolic) and the turn
      (circular) show up together again, as in finding 6.
    - **The price, kept:** the new rule in lift form is L(t+1)·L(t−1) = (L(i−1)·L(i+1))^cos θ, a power the operation
      doesn't build by composing (it gives whole-number powers), and its entries are complex. So the gap closes for a
      changed log, not for the old one, and the changed log steps outside what the operation alone writes. 4.4.20 did not
      take this rule: on Dec 4 it took finding 16's smooth four-part rule instead (Brennan, 14:52: "Swap it").
12. **Whole-number powers only** (asked on, 06:55; section J, in `Zigzag`).
    - **No growth: no mass.** With whole-number weights the circle's turn has cos θ = ±1 or 0 (`whole_circle_turns`):
      a zigzag that never turns (massless, the old massless log) or one that turns every tick and so never travels
      (`always_turning_still`). A mass needs cos θ strictly between 0 and 1, and whole numbers skip that gap. Lean
      covers the one-step circle turn; that no other whole-number rule (any turn weights, several hops per tick) does
      better is a short Fourier argument written out here, not in Lean: a rule that neither grows nor shrinks needs
      the two channels' growth factors to multiply to 1, which forces equal keep weights of size at most 1, and the
      trace of any whole-number rule's step, a bounded sum of cosines with whole coefficients, can only be 0, ±1, ±2
      or ±2·cos(nk), none of which has a mass gap.
    - **Steady growth: mass in whole numbers.** For any keep and turn weights, each channel obeys next + (a² − b²)·(two
      back) = a·(neighbours) (`channel_rule_any`). Keep 3 and turn 4i are whole numbers and give next + 25·(two back)
      = 3·(neighbours) (`pythagorean_rule`): in lift form L(t+1)·L(t−1)²⁵ = (L(i−1)·L(i+1))³, whole powers the
      operation builds by composing. Writing the log as 5 to the tick times a field and dividing out that steady
      growth leaves exactly the time-symmetric zigzag of finding 11 with cos θ = 3/5 (`divide_growth`). Any
      Pythagorean triple gives its own mass angle the same way.
    - **The cost is an arrow.** Run forward, whole numbers stay whole. Run back, the rule divides by 25: from rows "1
      at cell 0" and "all zero", the row before needs 25·x = 3 at cells ±1, which no whole number solves
      (`back_needs_roots`). So the whole-number zigzag with mass runs one way only: forward with powers, back only with
      roots, which the operation doesn't build. That is the log's append-only direction showing up from mass, but it
      is a reading: the growth is a steady change of scale shared by every cell, and whether that is physical (a
      change of units, as the local k work suggests) is open.
    - **Not changed:** no axiom or core result; 4.4.20's log keeps its rule. Both zigzag rules are on this page.
13. **Is the growth only a change of units?** (asked on, 07:01; section K, in `Zigzag`).
    - **Yes, at each tick.** In the log the operation is plain adding, and the only changes of units that respect
      adding are scalings (`additive_is_scaling`, whole numbers; over the rationals it is the same known fact). The
      growth of finding 12 is exactly such a scaling, by 5 each tick, and a factor shared by every cell drops out of
      every comparison made within one tick (`same_tick_ratio`). So no reading taken at a single tick can tell the
      growing rule from the time-symmetric one.
    - **The units change is the operation's own.** Scaling a log by a whole n is, on values, composing every value
      with itself n times: its slope is multiplied by the value's slope at each step (`selfPow_lift`), and doing that
      respects the operation (`selfPow_hom`). On a dial this is the known "multiplication by n" map; changing the
      units of the values themselves is a change of dial (4.4.29.38, `transport_hom`).
    - **But only forward.** Going back a tick needs the units shrunk by 5: a fifth root. In whole numbers that fails
      already at slope 2 (`no_fifth_root`: no whole y with y⁵ = 2). So the arrow of finding 12 is the one-way drift of
      the units: the clock-to-clock comparison is the only place the growth shows, and it shows as a direction.
    - **Where this leaves the writer-at-light-speed line:** step 3 holds as a zigzag (findings 10–11); in whole-number
      powers it needs a units drift that runs one way (findings 12–13). What stays open is whether 4.4.20's log
      should take this rule, which is a change to a core page and waits for Brennan.
14. **No grid** (Brennan, 07:17: "Why is is zig zagging? Is there a rectilinear grid being assumed?"; "Check it
    without a grid"; 07:18 "Zigzag seems wrong to me"; 07:20 "Grids stopped working though when we tried to show a
    particle keeps moving"). Section L, in `Zigzag`, works in open space: no cells, any direction of the plane.
    - **Yes, a grid was in the zigzag.** Findings 10 to 13 ran on the log's line of cells. On a line a piece moving
      at light speed has only two moves, left or right, so any turn can only show as a reversal.
    - **Light speed survives with no grid.** The speed along a direction (c, s) is c·σx + s·σy (Pauli's matrices, the
      smallest that work). Along every direction of the circle, not just the axes, it squares to 1, so a measured speed
      is always ±1 (`speed_one_every_way`). Asking that along two axes and one 3-4-5 diagonal already forces the two
      speeds to anticommute (`every_way_forces`), which is the rule that lets every direction work.
    - **The mass turn is a circle, forced.** Add mass as a third anticommuting piece and H² = p² + q² + m², the mass
      shell (`mass_shell_plane`); a mass that turns hyperbolically gives p² + q² − m², no gap (`hyper_mass_no_gap`),
      the same miss as finding 10's real turn. The mass turns the speed along x into the y direction
      (`mass_turns_speed`), and the turn carries it all the way round the circle at light speed
      (`mass_turn_is_circle`). This is Brennan's helix: the speed circles while the piece drifts.
    - **The zigzag is the circle's shadow.** A line has no y direction, so the part of the turn that goes into y is
      lost and only the x part shows, flipping between +1 and −1. The sharp reversals were the line's doing, not the
      operation's.
    - **Three directions need four components.** In 2 × 2 nothing anticommutes with σx, σy and σz together
      (`plane_is_full`), so a mass in full space needs a bigger matrix: Dirac's four components. Not built here.
    - **Side note, random cells** ([`nogrid.py`](nogrid.py) → [`nogrid_output.txt`](nogrid_output.txt); grids are
      shelved since the freeze and ring results, so this is only a side check). On randomly sprinkled cells every hop
      is a little under light speed (median 0.91 at 1600 cells in 1+1, 0.95 at 2000 in 2+1, rising with density, none
      at or above 1), link directions spread evenly round the circle, and in 2+1 a walker's turns fall at every angle
      (only about a fifth near a reversal). In 1+1 every turn is a reversal whatever the cells, because a line has only
      two light directions. So the zigzag goes away with the dimension, not with the grid.
    - **Not shown:** that the operation itself builds these matrices (the plane case uses the complex numbers of axiom
      6's reading and two-by-two arrays), and the circle as a path in space rather than a turning of the speed
      (Schrödinger's zitterbewegung reading). Both are open.
15. **The turning arrays built from the operation** (Brennan, 08:08: "Yes" to trying it; section M, in `Zigzag`).
    - **The pieces.** A value is a point z of the plane, the complex numbers of axiom 6's reading. A turn multiplies by
      a unit w (axiom 6: a turn the operation can undo is plain multiplication). Its undo, on the circle, is the
      mirror image across the real line: w times its mirror is 1 (`undo_is_inverse`).
    - **A speed is a flip.** Flip along w = undo, then turn by w. Done twice it is nothing, along every direction of the
      circle (`flip_twice`), so the measured speed is ±1 every way, with no grid. The speed along (c, s) is the flip
      along c + i·s (`speed_is_flip`). Flips along perpendicular directions anticommute (`flips_anticommute`).
    - **Mass is two flips.** Flip along x after flip along y is the quarter turn (`two_flips_turn`): two mirrors make a
      rotation. The quarter turn anticommutes with every flip (`quarter_flip`) and done twice is −1 (`quarter_twice`):
      a turn, so the mass makes the components circle.
    - **The rule comes out right.** With a, b the rates of change along x and y, the first-order rule G = a·flip_x +
      b·flip_y + m·quarter done twice is a² + b² − m² (`built_wave`), which is the wave rule ∂ₜ² = ∂ₓ² + ∂ᵧ² − m²
      (Klein–Gordon), a mass gap. (The minus sign is the gap here because a and b stand for rates of change, not
      wavenumbers; in finding 14's momentum form the same thing reads p² + q² + m².) Every piece is real: no second
      i is needed. This is the known two-component real (Majorana) form of Dirac's rule in the plane.
    - **What it uses:** axiom 6's reading (turns are complex multiplication, flagged) and one step: the undo, which is
      the inverse for turns on the circle, is applied to every value as the mirror (its only real-linear extension).
    - **Not built:** full space. Three directions plus a mass need four real components, two copies of the plane; the
      tensor product (3.3.3.3, C107) might give them; finding 16 does it.
16. **Full space from two copies** (Brennan, 13:13: "Try full space"; section N, in `Zigzag`).
    - **The join.** A value is a pair of plane values. Each speed flip is a plane flip inside the copies, joined with
      a plane piece across them: `s1` undoes both; `s2` flips along i and negates the second copy; `s3` flips along i
      and swaps the copies; the mass turn `mt` flips along i and turns the copies a quarter. Across-the-copies pieces
      are the plane's own flip and quarter turn acting on "which copy", so the join is the tensor product of two
      planes (3.3.3.3, C107), written out by hand here rather than taken from that page.
    - **Light speed every way.** Along every direction (a, b, c) of the sphere a² + b² + c² = 1 the speed flip done
      twice is nothing (`space_flip_twice`): a measured speed is ±1 in every direction of space.
    - **Mass is a turn.** The mass turn done twice is −1 (`NumberJobs.complex_in_join`, the complex slice of core
      result 2.3; it was `space_mass_twice` here), so mass makes the four parts circle.
    - **The rule comes out right.** G = a·s1 + b·s2 + c·s3 + m·mass done twice is a² + b² + c² − m² (`space_wave`):
      ∂ₜ² = ∂ₓ² + ∂ᵧ² + ∂_z² − m², Klein–Gordon in full space, a mass gap. This is the known real four-component
      (Majorana) form of Dirac's rule; four real parts is the smallest that works. Since Dec 17, 2026 `space_wave` is
      proved in `Lean_4_4_20_1__MassReading.lean` from the math side: the speeds done twice (`speed_twice`), the speeds
      and the mass turn anticommuting (`speed_mass_anticommute`), and the number-systems result's −1 slice
      (`NumberJobs.complex_in_join`). Reading that −1 as a mass is the position *Number systems in physics* (C144),
      split from core result 2.3 (C115) on Brennan's "Split it"; the math result needs none of this page's physics.
    - **One plane is too small.** No real map on one plane anticommutes with both plane flips and the quarter turn
      (`one_plane_too_small`), so the second copy is needed, as finding 14's `plane_is_full` said for complex 2 × 2.
    - **What it uses:** the same as finding 15 (axiom 6's flagged reading, the undo applied to every value) and the
      join of two copies. Not shown: that the join is forced (only that it works and that one copy fails), charge or a
      second kind of i, and anything about how the log would carry four parts. Dec 4: 4.4.20's log now runs on this rule
      (Brennan, 14:52: "Swap it"); writing it cell by cell is 4.4.20's open item 7.
17. **Is the join forced?** (Brennan, 13:35: "Check it"; section O, in `Zigzag`).
    - **In size, yes (Lean).** A mass turn has to square to −1. On one real part nothing does (`no_turn_one`); on three,
      the determinant of a square is a square (`det_sq`), never −1 (`no_turn_three`). On two, one plane, nothing
      fits beside both flips and the quarter turn (`one_plane_too_small`). So four real parts is the smallest count
      that holds three light-speed flips and a mass turn, and finding 16 shows four works. Any odd count fails the
      same way (known; only one and three are in Lean here).
    - **In form, yes by known math (not in Lean).** The rules the flips and mass obey (each flip squares to 1, the mass
      turn to −1, all pairwise anticommuting) define a real Clifford algebra, Cl(3,1), which is all 4 × 4 real
      matrices. That algebra has exactly one building block up to relabeling, and every system that works is a stack
      of copies of it (so its size is 4, 8, 12, …; 6 fails). And 4 × 4 real matrices are exactly two planes joined (2 × 2
      ⊗ 2 × 2). So finding 16's join is the only one, up to a change of labels, and a bigger one is just several copies.
    - **What's not forced:** which labels, and whether the world uses one copy or several (several would read as
      extra kinds of particle). Proving uniqueness in core Lean would need the structure theory of these algebras,
      not attempted.

18. **Grainy steps, smooth average** (Brennan, call, 15:02, relayed: "I think space is grainy underneath, so we
    definitely don't wanna assume that it's smooth"; "What we might say is that the average is smooth all the way
    down", meaning "the probability idea"; 15:04: "borrow ideas from quantum"). Checked in
    [`grainy.py`](grainy.py) → [`grainy_output.txt`](grainy_output.txt), on the built writer of finding 15 in 1+1: two
    parts, each step a light-speed hop, mass a turn mixing them. Light speed 1, m = 1, T = 3.
    - **A fixed grid: a miss, kept.** Summing over all paths on a regular grid of size ε (Feynman's checkerboard)
      matches the smooth kernel with an error that halves as ε halves (0.46, 0.21, 0.10, 0.05 for ε = 0.1 to 0.0125),
      but half the cells inside the cone stay empty at every ε: below its grain the average is as grainy as the grain.
      Smooth only in the limit, not all the way down.
    - **Grains in time: exact.** Let the mass turn happen only at random ticks (on average one per ε), shared by every
      path, with weight m·ε. Averaged over where the ticks fall, each step's turn is on average the smooth one, and
      the ticks are independent, so the whole average is exactly the smooth rule, at every grain size. The numbers
      agree: the error falls only as samples grow (ε = 0.2: 0.25 to 0.08 from 2,000 to 8,000 samples; ε = 0.05: 0.11 to 0.04; ε = 0.0125: 0.023 to 0.009).
      Known: Kac's random-clock (Poisson) picture of Dirac's rule in 1+1 (Gaveau, Jacobson, Kac and Schulman 1984).
    - **Grains in space: only in the limit.** Fix the grains at random places instead. Now a path can turn twice at
      the same grain, the steps aren't independent, and the average carries a bias that more samples barely move
      (ε = 0.2: 0.64 to 0.57) but finer grain does (ε = 0.05: 0.22 to 0.16; ε = 0.0125: 0.021 to 0.014).
    - **The probabilities stay lumpy.** What is exactly smooth is the averaged amplitude. The spread of probabilities
      from one tick placement to the next, relative to the smooth one, is 58 at ε = 0.2, 9.5 at 0.05 and 0.56 at 0.0125; it shrinks as the grain does but is
      never zero. So the smooth picture needs the placements summed the quantum way, as amplitudes, not one
      placement picked. That is the quantum borrowing (summing over histories, here including where the grains
      fall, as causal set theory does for its sprinklings), unproven here.
    - **Does it follow from what's proved?** No. Findings 15 to 17 are smooth-space rules; this is a reading laid
      on them. It needs: grains in time independent from tick to tick, the mass weight set to m times the grain, and
      the average taken over amplitudes. It breaks for grains fixed in space (only a limit), for a fixed grid (half
      empty), and for anything read off one placement.
    - **Note for axiom 6 (added Dec 4, 19:57, Brennan: "Yes"; a pointer, the rule unchanged):** "This doesn't assume smooth space: steps may be
      grainy. Smoothness, if any, belongs to the average over possibilities, including where the grains fall; taken
      that way the built light-speed rule comes out exactly smooth at every scale (4.4.20.1, finding 18)." Axiom 6
      itself doesn't use smoothness, so the note is a pointer, not a change to the rule.
19. **The join is the only one** (Brennan, 15:07: "let's prove that"; section P, in `Zigzag`).
    - **The rules as a definition.** `Works`: four maps of pairs (four real parts) that respect sums and rational
      scaling, three flips that square to 1, a mass turn that squares to −1, every two anticommuting.
    - **A seed always exists.** `works_has_seed`: every working system has a nonzero value w that E1 leaves alone and
      on which E4 acts as E2. The proof splits any value into four pieces, one of which, moved by a flip, is a seed.
    - **The seed fixes everything.** From the seed, coordinates go to values as c₀·w + c₁·E2 w + c₂·E3 w +
      c₃·E2 E3 w, and each Eᵢ then acts on coordinates as the standard Sᵢ, a fixed signed swap of the four coordinates,
      the same for every working system (`emb_intertwines`). Nothing is lost (`emb_injective`). `holds_standard`
      puts the three together, and `built_works` checks finding 16's join is one such system.
    - **What's cited:** that a faithful copy inside four real parts fills all four (an injective linear map of four
      numbers is onto, rank–nullity), so every working system on four parts is the standard one relabeled. In more
      parts the same seed argument finds a copy; that the rest splits into copies too is cited (finding 17).
    - **Built from the operation?** Every piece of the standard system is a signed swap, and finding 16's join is the
      operation's own flips and quarter turns; so the hand-written join was already the only one there is.
20. **Speeds named by the Doppler factor, for Reality Check** (Lean, Dec 4; section Q, `Doppler`). Name a velocity by its Doppler factor
    D ≥ 0, the element with lift D². Then everything stays rational: the speed is the size of (D² − 1)/(D² + 1), and
    the clock rate is 2D/(D² + 1). Below light exactly when D > 0 (`Doppler.below_iff`); light exactly at the wall
    D = 0 (`Doppler.light_iff_wall`); rate² = 1 − speed² (`Doppler.rate_sq`); and multiplying Doppler factors is the
    operation on the elements (D² − 1)/k (`Doppler.compose_is_operation`). This is the velocity kit Root Composition
    hands to Reality Check, where it proves the goals for light's speed limit (L1) and moving clocks (L5). Since a Dec 5
    review both are labelled adapted, not derived: the proofs are special relativity's algebra line for line and don't
    use `compose_is_operation`, so the operation gives the reading, not the proof; see
    [docs/REALITY-CHECK.md](../../../../../docs/REALITY-CHECK.md).
21. **The off-centre spin and the quantum, from the built rule and the grainy average** (Brennan, call, 21:34,
    relayed: "can we take a look at that and see if we can figure out how to do that?", on tying finding 7's off-centre
    writer into quantum; 21:35: "it's supposed to be smooth all the way down, but then on, on average it would get
    there... that's kind of how it works in the quantum world as far as predictions. So I'd be interested to see what
    might come of that approach"; 21:37: "the edges of the spinning thing should not move faster than light... how the
    propellers behave, when you get closer to light speed"). Section R, in `Zigzag`; checked in
    [`offcentre.py`](offcentre.py) → [`offcentre_output.txt`](offcentre_output.txt). Units: light speed 1, ħ 1.
    - **The offset is in the built rule** (`off_twice`, `offset_size`). Finding 16's rule moves a four-part value by
      ψ' = Gψ, G = s1∂ₓ + s2∂ᵧ + s3∂_z + m·mt. The writer's offset along each direction is Rᵢ = mt∘sᵢ/(2m), and
      Rᵢ∘Rᵢ = 1/(4m²) exactly, in every state: the writer sits ħ/(2mc) off its centre, always, along each direction.
      This is finding 7's offset, now derived instead of taken from Schrödinger and Hestenes.
    - **It goes round at light speed, twice the clock rate** (`speed_turns`, `offset_turns_back`). At rest the speed
      flip turns into the offset at rate 2m and the offset back into the speed with the opposite sign: a circle of
      radius 1/(2m) gone round at rate 2m, so the rim moves at exactly light speed (every speed flip squares to 1,
      finding 16). The doubled rate, which finding 7 left unexplained, is because the flip and the mass turn
      anticommute: the clock turns the value at m, and the speed, seen from both sides of the turn, turns at 2m.
      Numerically the averaged offset stays on radius 0.5000 and turns at rate ±2.0000, with nothing along the
      spin; figure, panel A.
    - **The circle carries spin ½, and twice that as a loop** (`spin_half`, `spin_kept`, `spin_turns_flips`,
      `loop_twice_spin`). The spin along z, ½·mt∘s1∘s2, squares to ¼ (readings ±½), is kept at rest, and its turn
      s1∘s2 turns the x flip into the y flip; its sign sets which way the offset goes round. The offset crossed with
      the momentum, m·(R_x s_y − R_y s_x), is exactly 2 × spin. Read as a current loop (charge e going round), that
      is a magnetic moment (e/2m)·2S: Dirac's g = 2. The loop reading is borrowed (Huang 1952; Barut and Zanghi
      1984); the identity is ours in Lean. For Brennan's propeller edge: a rim at light speed on radius ħ/(2mc)
      carries r·mc = ħ/2, the spin's size, so no smaller propeller could carry it without its edge passing light
      (the 1925 objection to a spinning electron); that count is a picture, not the operator statement.
    - **Grainy ticks, two kinds of turn** (figure, panel B; spin −½ state, 4,000 placements). Let the mass turn act
      only at random ticks, each multiplying by 1 + (m/λ)·mt, as finding 18 does.
      1. *Average the four-part value over where the ticks fall, then read the offset:* the circle, exactly in
         expectation; off it by 0.022, 0.014 and 0.007 at grains 1/4, 1/16 and 1/64 (sampling noise).
      2. *Read the offset from each placement, then average:* a spiral that closes in, radius after three turns 0.001,
         0.148 and 0.369 (circle 0.500; the expected e^{−λT(1 − cos 2θ)} gives 0.006, 0.155, 0.372). Finer grains
         close it more slowly, so it is the smooth circle only in the limit: the same lumpiness as finding 18's
         probabilities, now visible as a shrinking circle. Kept as the miss that shows the order matters.
      3. *Plain reversals at the same rate (Kac's telegraph walker):* the walker coasts out (1 − e^{−2mt})/(2m) and
         stops at 1/(2m) (sampled 0.507 against 0.500). Same grain, same length scale ħ/(2mc), no circle.
      So the off-centre circle is the grain's coasting length turned round: a plain reversal makes the average
      settle (the classical spreading of a random walk), the operation's quarter turn (mt∘mt = −1) makes it circle
      forever. Known: the analytic continuation from Kac's telegraph to Dirac (Gaveau, Jacobson, Kac and Schulman
      1984).
    - **What the average keeps** (`flips_mirror`, `mass_skew`, `mass_keeps_size`). The speed flips are mirrors and
      the mass turn is skew, so the quarter-turn average keeps the sum of squares of the four parts; the reversal
      walker's rule, m·(swap − 1), keeps the plain sum instead. Sums of squares are what quantum probabilities are
      made of, and plain sums what ordinary ones are. That the square is the probability (the Born rule) is borrowed;
      whether the operation forces it is open on [3.3.1](../../../../3__quantum/3_3_1__born-from-operation/README.md).
    - **The spread** (Brennan's "predictions" as averages). Because Rᵢ∘Rᵢ = 1/(4m²) in every state, no state puts
      the writer nearer its centre than ħ/(2mc) along any direction: the offset is a fixed floor under where the
      writer can be pinned. Known as the Compton-scale limit on locating a particle (Newton and Wigner 1949).
    - **In motion: the light-speed budget** (Brennan's propeller near the wall; figure, panel C; checked, not in
      Lean). With momentum p along x, E = √(p² + m²), the speed flip splits into a steady part of size p/E and a
      turning part of size m/E, and (p/E)² + (m/E)² = 1 exactly (checked at p = 0, 0.5, 1, 3, 10): the writer's
      light speed is shared between travel and turning. The crosswise offset shrinks to ħ/(2E) and turns at 2E. As
      the travel share nears 1 the turning share m/E = 1/γ, the moving clock's rate, goes to 0: at the wall the
      propeller has nothing left to turn with (finding 8's `wall_writer_centred` and `turning_share_is_clock`, now
      read off the built rule). Known: the steady and trembling parts of Dirac's velocity (Schrödinger 1930; Barut
      and Zanghi 1984).
    - **Caught on the way:** the semiclassical count (rim at light speed on radius ħ/(2mc) gives ħ/2) and the operator
      statement (loop = 2 × spin) differ by a factor 2; that factor is the g = 2, not a slip, but the "propeller
      carries the spin" picture is a reading of the first, not a theorem.
    - **What it doesn't settle:** why the quantum average sums amplitudes rather than picking one placement (still
      borrowed, finding 18); the Born square itself (3.3.1, open); the moving budget in Lean (it needs the momentum's
      complex phase, which this four-part form doesn't carry as one real number).

    ![Three panels. A: the averaged writer's offset going round its centre on a circle of radius ħ/2mc, the sense set by the spin. B: the same grainy ticks averaged three ways: average the value then read (the circle, dots on the smooth curve), read each then average (a closing spiral), and plain reversals (a classical walker that coasts out to ħ/2mc and stops). C: the light-speed budget in motion, the steady share p/E rising and the turning share m/E falling, their squares adding to 1](figures/la21_offcentre.png)

22. **The massive writer lasts and moves, for Reality Check** (Dec 5; section S, `Walker`; asked for Reality Check's
    target "something that lasts and moves", which seven targets wait on). Put finding 11's light-speed writer on a line
    with a turn weight: each cell holds a right part and a left part, a tick turns them (keep c, turn s, c² + s² = 1,
    the circle's turn of finding 11) and steps the right part right and the left part left.
    - **It lasts** (`coin_keeps`, `step_keeps`). The turn keeps each cell's sum of squares, and one tick keeps the total
      over a ring of any size: nothing is lost or made, tick after tick.
    - **It moves, below light speed** (`tick_square`, `speed_below`, `speed_top`, `speed_rest`, `massless_light`). A
      plane wave with e^{ik} = p + iq has a tick U with U² = 2cp·U − 1, so its frequency ω has cos ω = c·cos k. Its
      squared group speed c²(1 − p²)/(1 − c²p²) never passes c², and c² < 1 whenever there is a turn weight; it is
      exactly c at cos k = 0 and 0 at cos k = 1. With no turn weight (c² = 1) every wave that moves at all moves at
      light speed. So the turn weight is what lets the writer go slower than light, as finding 21's light-speed budget
      says in full space.
    - **What it doesn't settle:** the shape spreads, as a free electron's does, so "lasts" here is a kept total, not a
      held bump (C100 still stands: no travelling bump keeps its shape). Its turn now follows from axiom 2's own zero (C119), but
      it rests on axiom 6's tick and axiom 7's complex values, both still flagged, so it is partly derived, and nothing yet bars it from decaying into lighter things, which is what Reality Check's M1 asks. One
      dimension only. Known math: the Feynman checkerboard (Feynman and Hibbs 1965) and the one-dimensional quantum walk
      (Meyer 1996; Bialynicki-Birula 1994); the identities are standard, ours only in core Lean from the operation's turn.

## What it means

His picture holds with one correction (lean the helix, not only its circle) and one requirement (the lean must be
hyperbolic). That requirement is a real fork: the turns at a cell are circular (axiom 6, complex values), but the
lean between time and space must be hyperbolic. The axioms do have a time direction set apart from space (C81 lists
it among what the axioms give for Lovelock, a checked claim, not Lean), and the operation already has a speed wall
that is the same for every observer (4.4.20, H9: c ∘ v = c on the s rung). So the lean reading fits what is there, and
finding 5 closes the question it left: on the real line the operation's multiplication of lifts is a hyperbolic lean,
its wall is that lean's light speed, and a circular lean can't come from it. "Speed is the clock's lean" is then a
statement about the operation, with one ruler choice (lift = Doppler factor squared) that only sets units. Most of
this was already on main (4.1.1, Nov 25; 4.4.20 H9); what the check adds is the tie to the leaning clock, the clock
stopping exactly at the wall, the one-sidedness, and that no circle can be kept. The fork this left, why a particle needs both
circular turns and a hyperbolic lean, finding 6 answers with Brennan's spin axis: both are what keeps one form with
one minus sign, and one complex value of the operation carries both at once for the propeller case. What it doesn't
answer is why the form has that one minus sign (one time, three space): that is C47's checked claim and C23's
readouts, not derived here, and the turns at a cell (axiom 6) being complex is still axiom 7's reading.

## Assumptions

- A particle carries a clock that turns at a steady rate w along its own time (axiom 2's clock; the turn rate is
  taken, not derived).
- The lean between time and space is hyperbolic. Findings 1 to 4 take this from relativity; finding 5 shows the
  operation's real multiplication gives it, once its lift is read as the Doppler factor squared (a ruler choice that
  sets units).
- Units with the speed limit equal to 1.
- Finding 6 takes the form t² − x² − y² − z² (one time, three space) as given (C47, checked; C23); the loop picture
  is a point on a rigid circle in the particle's own frame, computed numerically in `spin_axis.py`.
- Finding 7 reads the writer of a particle's place as a point set off its centre; the zitterbewegung numbers are
  Schrödinger's and Hestenes', unproven here. The Møller shift is proved for a body described by its total energy,
  momentum and angular momentum in 1 + 2 dimensions; the spin ħ/2 is taken.
- Finding 9 takes spin in half steps of ħ, Møller's picture of a body turning as a whole with no part past light,
  and the soup knot's numbers from its saved run (4.4.29.37, itself a forced fit); the half-step topology is cited,
  not proved here.
- Finding 21's offset, circle, spin and loop identities are in Lean on the built four-part rule at rest; the
  moving budget and the grainy averages are numerical (numpy, fixed seed). The loop-as-magnetic-moment reading
  (g = 2), the propeller count r·mc = ħ/2, reading sums of squares as probabilities (Born), and summing grain
  placements as amplitudes are borrowed from quantum, unproven here. The grainy ticks use finding 18's weight m/λ.
- Finding 19 works with four real parts (pairs of Gaussian rationals); that a faithful copy fills them is rank–nullity,
  cited. The flips and mass turn are assumed linear over the rationals.
- Finding 18 is numerical (numpy, fixed seed), in 1+1 with the fine step h = 0.01 standing in for smooth; grains in
  time are independent from tick to tick with the mass weight m·ε, a modeling choice; the exactness for grains in
  time is the independence argument (known), checked, not in Lean; summing placements as amplitudes is borrowed from
  quantum (unproven here).
- Finding 17's form part (one block up to relabeling) is known algebra cited, not in Lean; the size part is in Lean for
  one, two and three parts.
- Finding 16 adds the join of two copies, written out by hand; it is not derived from 3.3.3.3's tensor product in Lean.
- Finding 15 rests on axiom 6's flagged reading and applies the undo to every value as the mirror.
- Finding 14 is in the plane (2+1) with Pauli matrices, which are brought in, not built from the operation; the step
  to full space with four components is the known Dirac algebra, not in Lean here. The random-cells side check is
  numerical and seeded.
- Finding 13 reads a shared scale factor as a change of units; the whole-number fifth-root check is one value, the
  general fact (most whole slopes have no fifth root) is known and not in Lean here.
- Finding 12's no-growth bound is in Lean for the one-step circle turn only; the general case is an argument on the
  page. Its growth factor is read as a steady change of scale.
- Finding 11 works with values in the Gaussian rationals (a stand-in for complex numbers with rational parts); its
  new mass rule uses a weight cos θ, a power the operation doesn't build.
- Finding 10 uses the self-writing log of 4.4.20 in logarithms of the lifts, with the mass term of H12; its step 2
  reads a lift as the ratio of the log's two signal coordinates; step 3's zigzag is a reading.
- Everything is proved in Lean on rationals or whole numbers; "a closed circle returns to its start" (finding 1) is
  stated, not proved.
- Finding 22 works with Gaussian-rational values and rational turn weights (c = 3/5 after dividing out the growth, as in
  finding 12), on a ring so the total is finite. The squared group speed c²(1 − p²)/(1 − c²p²) is (dω/dk)² from cos ω =
  c·cos k, differentiated by hand; Lean proves the frequency rule and the bounds on that formula, not the derivative.

## Known vs new

- **Known:** speed as the tilt of a worldline, time dilation and velocity addition from hyperbolic rotations
  (Minkowski 1908); a particle's internal clock read in a moving frame as a matter wave (de Broglie 1924); the
  electron's path as a helix whose axis is its mean velocity (Schrödinger 1930's zitterbewegung; Hestenes 1990).
- **Reframing (ours):** reading these as the time helix of 4.4.20 leaning, with the angle as the wave and the climb as
  the clock, and the check that a circular lean (the turns of axiom 6) can't be the lean.
- **Known:** the Doppler factor multiplies as speeds compose (Bondi's k-calculus, 1964), and a real squeeze keeps
  only hyperbolas (linear algebra). That velocity addition is the circle operation was shown here in 4.1.1.
- **Known:** rotations and boosts as the two halves of the Lorentz group, kept by one form with one minus sign; a
  boost and a rotation about the same axis commute (in SL(2, C) a single complex number does both, a loxodromic map),
  while a rotation across the boost does not (Thomas 1926, Wigner 1939 on helicity); the trochoid and cycloid.
- **Known:** the off-centre point as zitterbewegung, a light-speed helix of radius ħ/(2mc) around the mean path
  (Schrödinger 1930, Hestenes 1990); the curtate, common and prolate trochoids.
- **Known:** the frame-dependent centre of mass of a spinning body and its disc of radius S/(Mc) (Møller 1949), and
  that a body with positive energy must be at least that wide (Møller's minimum size).
- **Known:** spin ½ allowed for a soliton with an odd count (Finkelstein and Rubinstein 1968; Hopf knots, Krusch and
  Speight 2006); Derrick's scaling balance.
- **Known:** a light cone from a local rule (Lieb–Robinson); a particle as a zigzag at light speed whose turning rate
  is its mass (Feynman and Hibbs 1965, the checkerboard; Penrose's zig-zag picture); the two light-cone coordinates
  and the Doppler factor as their stretch (Bondi).
- **Known:** a quantum walk with a coin keeps its total weight and its waves obey cos ω = c·cos k, so their group
  speed stays at or below c < 1 (Meyer 1996; Bialynicki-Birula 1994); finding 22 proves these in core Lean (Lean, ours).
- **Known:** each component of a two-state quantum walk obeys a second-order rule with the neighbours weighted by the
  keep amplitude (discrete-time quantum walks; Meyer 1996); a real (probability) turn gives Kac's telegraph instead
  (Kac 1974), the circle's turn gives Feynman's checkerboard.
- **Known:** cyclotomic and Kronecker-type facts (a whole-number trace on the unit circle takes few values);
  Pythagorean angles as rational rotations.
- **Known:** the speed operator of Dirac's equation has eigenvalues ±c (Breit 1928) and its trembling turn
  (Schrödinger 1930, zitterbewegung); the Clifford relations as the condition for the mass shell (Dirac 1928); the
  zigzag as Dirac in 1+1 (Feynman–Hibbs; Gaveau, Jacobson, Kac and Schulman 1984); links in a sprinkling hugging the
  light cone (Bombelli, Henson and Sorkin 2009). Hestenes reads the turn as a circle.
- **Known:** two mirrors make a rotation; the real Majorana forms of Dirac's equation in 2+1 and 3+1 dimensions, and
  that four real components is the smallest in 3+1 (real Clifford algebra Cl(3,1) ≅ 4 × 4 real matrices, a simple
  algebra with one irreducible module; Lawson and Michelsohn 1989, Porteous 1995); a complex structure needs an even
  dimension.
- **Reframing (ours):** the plane's speed and mass arrays as turns and their undo from the operation.
- **Known:** Feynman's checkerboard converges to Dirac's kernel as the grid shrinks; a random (Poisson) clock gives
  Dirac's rule exactly in expectation (Kac; Gaveau, Jacobson, Kac and Schulman 1984); random sprinklings keep
  symmetry in distribution that a lattice breaks (Bombelli, Henson and Sorkin 2009). **Reframing (ours):** Brennan's
  "grainy, but the average smooth all the way down" as exactly the random-clock case, with the fixed-grid and
  fixed-space-grain cases as the misses.
- **Known:** zitterbewegung's radius ħ/(2mc) and rate 2mc²/ħ, Dirac velocity eigenvalues ±c (Schrödinger 1930,
  Breit 1928); spin and the g = 2 moment read from the trembling loop (Huang 1952; Barut and Zanghi 1984; Hestenes
  1990); steady and trembling velocity parts with squares adding to c²; the telegraph-to-Dirac continuation (Gaveau,
  Jacobson, Kac and Schulman 1984); the Compton-scale floor on locating a particle (Newton and Wigner 1949); the
  spinning-electron surface speed objection (Uhlenbeck and Goudsmit 1925, raised by Lorentz). **Reframing (ours):**
  all of it read off the operation's own built rule, with Lean proofs of the offset, circle, spin and loop; and
  Brennan's grainy average as the switch between classical settling (plain reversals) and quantum circling (the
  operation's quarter turn), with the read-each-then-average spiral as the visible cost of picking one placement.
- **Known:** a real Clifford algebra's module is unique up to relabeling and copies (Lawson and Michelsohn 1989).
  **New in form, small:** the seed-and-intertwiner proof for Cl(3,1) on four real parts written out in core Lean.
- **Reframing (ours):** the log's zigzag as the line's shadow of that circle, and light speed in every direction as
  what forces the circle.
- **Known:** additive maps of the whole numbers and rationals are scalings; a formal group's "multiplication by n" map
  is a homomorphism; most whole numbers have no whole fifth root.
- **New (small, ours):** the growth that whole-number mass needs is a change of units the operation makes forward only.
- **New (small, ours):** a whole-number zigzag with mass exists only with a steady growth per tick, and that growth
  makes it run one way (forward with powers, back with roots).
- **New (small, ours):** the log's mass term is a step that stays put, so the log with mass is no zigzag (parity), and
  the reweighted log is one, needing the circle's turn.
- **New (small, ours):** in the operation's self-writing log the front carries a change whole at exactly one cell per
  row, with or without mass, and reading lifts off the log's two signal directions makes that front the wall; the
  wall as the one lift the space–time swap leaves alone.
- **New (small, ours):** the soup knot's mass times size set by the twist strength alone, so spin's disc puts a floor
  under the twist strength's free knob (about ħc/700 for the charge-one knot, rough).
- **Known:** massless particles have only two helicity states, the spin along or against the motion (Wigner 1939);
  no sharp position for them (Newton and Wigner 1949); "everything moves through spacetime at c", the turning share
  as the clock rate, is a common teaching picture.
- **Reframing (ours):** light as the case where the writer's whole light-speed budget goes into travel, leaving no
  offset and no turning but a twist about the motion (Brennan's "that's why light is light").
- **Reframing (ours):** the writer of a particle's place in time sitting off its centre (Brennan), as what makes the
  internal turn show as a shape in space.
- **Reframing (ours):** Brennan's spin axis at any angle as the answer to why both a turn and a lean; the propeller
  case as one complex value of the operation, size the lean and angle the turn.
- **Reframing (ours):** the operation's wall as the leaning clock's light speed, where the clock stops; the wall being
  one light speed only, with the other at infinity.

## Sources

- H. Minkowski, "Raum und Zeit", Physikalische Zeitschrift 10 (1909) 104–111.
- L. de Broglie, *Recherches sur la théorie des quanta*, thesis, Paris (1924).
- E. Schrödinger, "Über die kräftefreie Bewegung in der relativistischen Quantenmechanik", Sitzungsber. Preuss. Akad.
  Wiss. (1930) 418–428.
- H. Bondi, *Relativity and Common Sense*, Doubleday (1964), the k-calculus.
- C. Møller, "On the definition of the centre of gravity of an arbitrary closed system in the theory of relativity",
  Communications of the Dublin Institute for Advanced Studies A5 (1949).
- L. H. Thomas, "The motion of the spinning electron", Nature 117 (1926) 514.
- D. A. Meyer, "From quantum cellular automata to quantum lattice gases", Journal of Statistical Physics 85 (1996)
  551–574.
- K. Huang, "On the zitterbewegung of the Dirac electron", American Journal of Physics 20 (1952) 479–484.
- A. O. Barut and N. Zanghi, "Classical model of the Dirac electron", Physical Review Letters 52 (1984) 2009–2012.
- T. D. Newton and E. P. Wigner, "Localized states for elementary systems", Reviews of Modern Physics 21 (1949)
  400–406.
- M. Kac, "A stochastic model related to the telegrapher's equation", Rocky Mountain Journal of Mathematics 4 (1974)
  497–509.
- R. P. Feynman and A. R. Hibbs, *Quantum Mechanics and Path Integrals*, McGraw-Hill (1965), problem 2-6.
- R. Penrose, *The Road to Reality*, Jonathan Cape (2004), section 25.2.
- D. Finkelstein and J. Rubinstein, "Connection between spin, statistics, and kinks", Journal of Mathematical Physics
  9 (1968) 1762–1779.
- S. Krusch and J. M. Speight, "Fermionic quantization of Hopf solitons", Communications in Mathematical Physics 264
  (2006) 391–410.
- T. D. Newton and E. P. Wigner, "Localized states for elementary systems", Reviews of Modern Physics 21 (1949) 400–406.
- E. Wigner, "On unitary representations of the inhomogeneous Lorentz group", Annals of Mathematics 40 (1939) 149–204.
- B. Gaveau, T. Jacobson, M. Kac and L. S. Schulman, "Relativistic extension of the analogy between quantum mechanics
  and Brownian motion", Physical Review Letters 53 (1984) 419–422.
- L. Bombelli, J. Henson and R. D. Sorkin, "Discreteness without symmetry breaking: a theorem", Modern Physics Letters
  A 24 (2009) 2579–2587.
- H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton (1989), chapter I.
- D. Hestenes, "The zitterbewegung interpretation of quantum mechanics", Foundations of Physics 20 (1990) 1213–1232.
