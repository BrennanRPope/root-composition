# The birth of a prime

**Tree [7.4.1-S](../../../docs/TREE.md)** · solid · 7 Pure-math branches › 7.4 Numbers and primes

Nov 25, 2026 · Brennan Pope

> Copied into the repo on Nov 29, 2026 from the page on claude.ai, so it can be read without access to that page. Written Nov 25, 2026, before the 1.0 names: mult-add is now the circle operation ∘₁. Its pictures are the files in figures/.

**A prime is born at the first spot that every earlier prime's wave misses.** Each prime sends out a wave with its own stride that knocks out its multiples. The composites are where waves land; the primes are the vacuum between them, as the starting intuition had it.

The shape has two faces that mirror each other. Seen from below, each prime is a coil of period p along the number line, and primes appear where no coil touches down. Seen from above, each zero of Riemann's zeta function is a cone-shaped coil along log x, and adding 1,000 of those coils bends a straight line into the prime staircase, step for step (Section 5). Euler's product is literally a mult-add of one number per prime, so the operation's cube is the exact bookkeeping of the sieve.

What this does not give is a shortcut to the next prime. The best local guess ("the next open spot on the wheel") is right about a third of the time at 50 million, and certainty needs the whole sieve. Everything below is checked numerically; every geometric fact here is known, and the honest ratings are in Section 8.

## 1. Birth: waves that miss

Picture each prime as a frog that hops along the number line with stride p, starting from itself. Every spot a frog lands on is a composite. Walk left to right: the first spot no frog has reached is a new prime, and at that moment it gets its own frog. 2 is born and hops; 3 is the first spot 2 misses; 5 is the first spot 2 and 3 both miss; and so on. 11 is born because the strides 2, 3, 5 and 7 all step over it.

One more detail is geometric and exact: a new prime p first matters at p × p. Every smaller multiple of p already has a smaller factor, so some earlier frog got there first. That is why checking primes up to √x is enough.

The same picture as waves: give each prime the wave |sin(πx/p)|, which is zero exactly on its multiples. Multiply the waves together. The product is zero on every composite, and the whole numbers where it stays above zero are the primes. This product of sines is an exact prime detector (for numbers below the square of the next prime). It is the "vacuum" idea made literal: the primes are where the product of waves has not been pulled to zero.

The third face is a helix. Wrap each prime's wave into a coil around the number line, one full turn every p steps, touching bottom on its multiples. The primes are the whole numbers where no coil is at the bottom. That is the geometric version of "x is prime when x is not 0 on any prime's clock".

*Figures 1 and 2 below: the hops and the product of waves. The coils are drawn in Figure 8, beside the zero coils.*

![Figure 1: each prime hops with stride p; gold stars are the spots no hop reaches, the new primes](figures/p1_hops.png)

![Figure 2: four sine waves multiplied together are zero on every composite; the primes 11 to 113 are where the product stays above zero](figures/p2_wave_product.png)

## 2. The wheel: how one new prime reshapes everything

After 2, 3 and 5 are born, every number falls into one of 30 slots, and only 8 slots can ever hold a prime: 1, 7, 11, 13, 17, 19, 23, 29. The gaps between those open spokes repeat forever as 6, 4, 2, 4, 2, 4, 6, 2. This wheel is the sieve's memory at that stage.

The birth of 7 is a precise geometric move:

1. Wind the 30-wheel around 7 times, making a spiral of 210 slots with 56 open spots.
2. 7 lands on exactly 8 of them, one on each spoke (7 × 1, 7 × 7, 7 × 11, … 7 × 29).
3. 48 open spots remain, and the gap pattern now has 48 entries.
4. The next prime, 11, is the first open spot after 1. This is always true: the first survivor after 1 on the wheel of the first k primes is the (k+1)-th prime.

Repeat the move and the gap pattern evolves in a strict, countable way. Gaps 2 and 4 stay exactly tied at every stage (both multiply by p − 2). Gap 6 overtakes them once 11 is born, which is why 6 is the most common gap between primes in the range we can see. After 19, the wheel of 9,699,690 has 1,658,880 open spokes and its longest gap is 34.

This exact bookkeeping is known: Fred Holt and Helgi Rudd model the gap populations through the sieve stages as a discrete dynamical system, with limit ratios such as gap 6 : gap 2 → 2 and gap 30 : gap 2 → 8/3. It also explains the "jumping champion" conjecture of Odlyzko, Rubinstein and Wolf: the most common gap should step through the primorials 6, 30, 210, 2310, because each is the gap the wheel favours most at its stage.

*Figures 3 and 4 below: the wheel of 30 and its 7-fold spiral, then the gap populations stage by stage.*

![Figure 3: the wheel of 30 with 8 open spokes, and the same wheel wound 7 times, where 7 knocks out one spot per spoke](figures/p3_wheel.png)

![Figure 4: how the share of each gap size changes as each prime is born, and the full gap pattern after 19](figures/p4_wheel_gaps.png)

## 3. Euler's product is a mult-add

Euler's product over primes is the operation, word for word. Recall a ⊕ b = a + b + ab = (1 + a)(1 + b) − 1. Any product of (1 + something) terms, minus 1, is a mult-add of the somethings. So:

```latex
\zeta(s) - 1 \;=\; \bigoplus_{p} \frac{1}{p^{s}-1}
\qquad\qquad
\frac{1}{\zeta(s)} - 1 \;=\; \bigoplus_{p} \left(-p^{-s}\right)
```

I checked both numerically by mult-adding prime by prime up to 200,000: at s = 2 the left one gives 0.644933 against ζ(2) − 1 = 0.644934, and the right one gives −0.392073 against 1/ζ(2) − 1 = −0.392073.

Now expand the mult-add of three numbers the way it was done for the cube: a ⊕ b ⊕ c = (a + b + c) + (ab + ac + bc) + abc. With one number per prime, each corner of the cube is a combination of primes, which is a squarefree number:

- Layer 0: 1
- Layer 1: 2, 3, 5
- Layer 2: 6, 10, 15
- Layer 3: 30

That is the Pascal layering 1, 3, 3, 1 again, now with every corner a whole number. Four primes give the 4-cube with layers 1, 4, 6, 4, 1 and corners 1 up to 210. The full ζ(s) is bigger than the cube: each prime can appear to any power, so its corners spread out to a whole grid of prime powers (2ᵃ × 3ᵇ × …). The reciprocal 1/ζ(s) is the surprise: it lives only on the unit cube, because each factor (1 − p⁻ˢ) has just two terms.

*Figure 5 below: the cube, the 4-cube in layers, and the grid with the unit cube boxed.*

![Figure 5: the mult-add cube of 2, 3, 5 with signed corners, the 4-cube in layers, and the grid of prime powers with the unit cube boxed](figures/p5_cube.png)

## 4. Corner signs: the cube counts the primes

Give each corner the sign of its layer: + on even layers, − on odd layers. That sign is the Möbius function μ(n). It is +1 for 1, 6, 10, 15; −1 for 2, 3, 5, 30; and 0 for anything off the cube (any number with a repeated prime, like 4 or 12).

The signed cube is the sieve's exact counting rule (inclusion–exclusion, Legendre 1808). To count the numbers up to x that no prime in the cube divides, add ⌊x/d⌋ over every corner d with its sign:

```latex
\#\{\, n \le x : \text{no } p \le \sqrt{x} \text{ divides } n \,\} \;=\; \sum_{d \,\in\, \text{cube}} \mu(d) \left\lfloor \frac{x}{d} \right\rfloor
```

For x = 1000 the cube has 11 dimensions (primes 2 to 31) and 2,048 corners. Summed layer by layer the count runs 1000, −560, 414, 135, 158 and then stops moving: 158 is exact (the primes from 37 to 997, plus the number 1). Even layers overshoot and odd layers undershoot; each layer corrects the overcount of the one before. Layers 5 to 11 add nothing, because those corners are products bigger than 1000.

Two honest lessons come out of the cube:

- **The rounding matters.** Replace each ⌊x/d⌋ with the smooth x/d and the cube collapses to x × ∏(1 − 1/p). That estimate drifts above the truth: +5.7% at 100 million, creeping toward a permanent 12% overcount (Mertens' factor 2e^−γ ≈ 1.1229). The small leftovers at each corner add up to real information that no smooth corner weight can hold.
- **The parity wall.** Sieve methods only ever see the corners through their signs, which is to say through the parity of the layer. Selberg (1949) showed this is a real limit: a sieve alone cannot tell numbers with an odd count of prime factors from those with an even count. In the cube picture, the sieve sees which half of the cube a number sits in, never which corner. This is the main reason the twin prime conjecture is still open.

*Figure 6 below: the layer-by-layer count, and the smooth cube drifting off.*

![Figure 6: Legendre's count for x = 1000 summed layer by layer, and the smooth cube estimate drifting above the truth](figures/p6_legendre.png)

## 5. The music: the primes built from spirals

This is the clearest picture of the shape this page looks for. Take the zeros of the zeta function, ρ = ½ + iγ, with γ = 14.13, 21.02, 25.01, … (I computed the first 1,000). Each zero gives one pure wave, cos(γ · log x). Add 1,000 of them. Nothing about primes goes in, yet the sum spikes at every prime and every prime power, and nowhere else (Figure 7, top).

Riemann's explicit formula makes it exact. Start with the straight line x and subtract one term per zero:

```latex
\psi(x) \;=\; x \;-\; \sum_{\rho} \frac{x^{\rho}}{\rho} \;-\; \log 2\pi \;-\; \tfrac{1}{2}\log\!\left(1 - x^{-2}\right)
```

Here ψ(x) is the prime staircase: it climbs by log p at each prime power p, p², p³, …. With 10 zeros the line only wobbles. With 100 it has kinks where the primes are. With 1,000 it lies on the staircase step for step up to 60 (Figure 7, bottom). At x = 31.5 the 1,000-zero formula gives 31.93 against the true 31.91.

Each zero's term is a helix, the same object reached through i. In the coordinate t = log x, the term x^ρ/ρ = e^(t/2) · e^(iγt)/ρ is a coil that turns at rate γ and widens like √x: a conical helix. So the picture has two families of helices that mirror each other:

|  | Sieve side | Zero side |
| --- | --- | --- |
| One helix per | prime p | zeta zero γ |
| Runs along | x | log x |
| Turns every | p steps | 2π/γ in log x |
| Primes appear where | no helix touches bottom | the helices' shadows pile up |

This duality is the deepest known shape behind the primes. It is a Fourier transform: primes and zeros are each other's spectrum (Riemann 1859, von Mangoldt 1895; the spikes picture is in Mazur and Stein's book and in Sakhr, Bhaduri and van Zyl 2003). The Riemann Hypothesis says every coil has the same widening rate √x, which is exactly the statement that the primes never stray from x by much more than √x.

*Figures 7 and 8 below: the music and the staircase, then the two families of helices side by side.*

![Figure 7: 1,000 zeta-zero waves spike at the primes; the explicit formula bends the line x into the prime staircase](figures/p7_music.png)

![Figure 8: the sieve as helices along x, and the zeta zeros as conical helices along log x](figures/p9_helices.png)

## 6. Coin flips, wheels and twin primes

The crudest model of the primes is a coin flip: call each number near x prime with probability 1/log x (Cramér 1936). It gets the overall count right and predicts the average gap of about log x. It also predicts record gaps of about (log p)², and the real record gaps hug that line: the biggest gap below 100 million is 220, after 47,326,693, against (log p)² ≈ 312.

The coin flip is blind to the wheel, and that is where it fails. It says twin primes (n, n + 2) should be about as rare as two independent flips. The wheel disagrees prime by prime: mod 2, two odd numbers are always both odd, which doubles the chance; mod 3, only 1 of 3 slots lets both survive instead of the naive 4 of 9, and so on. Multiply each prime's vote and you get Hardy and Littlewood's correction (1923), a product over primes, which in this project's notation is a mult-add of one local correction per prime:

```latex
C_2 \;=\; \prod_{p \ge 3} \frac{p(p-2)}{(p-1)^2} \;=\; 1 + \bigoplus_{p\ge 3}\left(\frac{p(p-2)}{(p-1)^2} - 1\right) \;\approx\; 0.66016
```

Counting every pattern up to 100 million against these wheel-corrected predictions:

| Pattern | Actual | Predicted | Coin flip |
| --- | --- | --- | --- |
| Twins (n, n+2) | 440,312 | 440,377 | 333,530 |
| Cousins (n, n+4) | 440,258 | 440,377 | 333,530 |
| (n, n+6) | 879,908 | 880,754 | 333,530 |
| (n, n+2, n+6) | 55,600 | 55,494 | 19,414 |
| (n, n+4, n+6) | 55,556 | 55,494 | 19,414 |
| (n, n+2, n+6, n+8) | 4,768 | 4,735 | 1,141 |

The wheel's product lands within 0.7% on every row; the coin flip misses by 30% to 300%. The wheel also explains the zeros: (n, n+2, n+4) happens only once (3, 5, 7), because the 3-wheel always lands on one of the three. So the local shape (the wheels) controls patterns, and the global shape (the zeros) controls the overall count.

*Figure 9 below: the pattern counts, the twin-prime votes per prime, and the record gaps.*

![Figure 9: prime pattern counts against the wheel-corrected predictions, the twin-prime vote of each prime, and record gaps against Cramér's line](figures/p8_patterns_gaps.png)

## 7. Testing the gut feeling

The starting intuition had two parts: that there is an underlying shape to how primes are born, and that this approach might predict them. The first part holds up. The second does not, as far as anyone knows, and the tests show why.

**Exact formulas exist, and none is a shortcut.** The product of sines in Section 1 is an exact test, but computing it is the sieve. Willans (1964) wrote a closed formula for the n-th prime using Wilson's theorem; it sums about 2ⁿ terms. Mills (1947) proved a constant A ≈ 1.3064 exists so that ⌊A^(3ⁿ)⌋ is always prime, but finding A's digits needs the primes first.

**The best local guess, tested.** The natural mult-add guess is "the next prime is born at the next open spot on the wheel". I tested it on all 5.7 million primes between 1 million and 100 million:

| Guess for the next prime | Right |
| --- | --- |
| Next odd number | 7.6% |
| Next open spot, wheel of 30 | 20.3% |
| Wheel of 210 | 24.3% |
| Wheel of 2,310 | 27.0% |
| Wheel of 30,030 | 29.5% |
| Wheel of 510,510 | 31.5% |
| Wheel of 9,699,690 | 33.3% |

Each new prime on the wheel adds a few points, closely following the rule (1/log x) ÷ (fraction of spots the wheel leaves open). The rate only reaches 100% when the wheel holds every prime up to √x, which is the full sieve.

**Where the information lives.** The wheels are local: each one knows only its own prime. The cube adds them up exactly, but Section 4 showed the smooth version is off by up to 12%, and the leftovers carry the real information. That information is exactly what the zeta zeros encode. The explicit formula is exact, but to pin down individual primes near x you need roughly as many zeros as there are numbers to sort. So the birth of a prime is fully determined, and the shape is real and geometric, but there is no cheaper description of it than all the earlier primes, or all the zeros.

**No new lead this time.** I looked for a parallel to the soliton weighted-cube lead and did not find one with substance. The cube with μ(d) signs and 1/dˢ weights is the standard Euler/Möbius picture; reading the parity problem as "the sieve sees only which half of the cube" is a clean restatement of Selberg, not a new result.

*Figure 10 below: the wheel-guess test.*

![Figure 10: how often the next open spot on the wheel is the next prime, for wheels of growing size](figures/p10_wheel_guess.png)

## 8. Known vs new, and honest ratings

Every piece of mathematics here is known. What is new here is the single lens that holds them: one mult-add per prime, read as a cube.

| Idea | Status | Rating |
| --- | --- | --- |
| Primes as the gaps where products never land | Known: Sieve of Eratosthenes | Solid, and the right intuition |
| Product of sine waves as a prime detector | Known (a standard exercise; equivalent to the sieve) | Pretty, no new power |
| Wheel spiral and how one prime reshapes the gap pattern | Known: Holt and Rudd's sieve dynamics; jumping champions (Odlyzko, Rubinstein, Wolf 1999; Goldston and Ledoan 2011) | Best "birth" picture; strong for the doc's visuals |
| ζ(s) − 1 and 1/ζ(s) − 1 as mult-adds over primes | Known: Euler's product, rewritten in this project's notation | Exact; a good bridge into the operation's algebra |
| Cube corners = squarefree numbers, sign = Möbius, sum = Legendre's count | Known: inclusion–exclusion, Legendre 1808 | Exact, and the cleanest mult-add fit |
| Smooth cube overcounts by Mertens' 2e^−γ | Known: Mertens 1874; Granville 1995 on Cramér's model | Important lesson: corners alone don't hold the information |
| Parity problem as "which half of the cube" | Known: Selberg 1949; my phrasing | Useful picture, not new math |
| Zeros as conical helices; primes rebuilt from 1,000 waves | Known: Riemann 1859, von Mangoldt 1895 | The deepest shape on offer; ties to the helix idea |
| Twin and k-tuple densities as products over primes | Known: Hardy and Littlewood 1923 (conjectured, matches data to 0.7%) | Exact local shape, still unproved |
| A predictive formula from mult-add | Not found; best guess right 33% of the time | Honest no |

The two most promising next steps for the framework are drawing the zero-helices as one family of coils on a single cone (the Riemann Hypothesis as a geometric statement), and writing the cube with weighted corners (μ(d)/dˢ) alongside the soliton cube, so the two weighted cubes sit side by side in the notes. Neither is new mathematics; both are good pictures for a common framework.

## Sources

- [Combinatorics of the gaps between primes](https://arxiv.org/pdf/1510.00743), Fred B. Holt with Helgi Rudd (2015): gap populations through the sieve stages, limit ratios.
- [The jumping champion conjecture](https://arxiv.org/pdf/1102.4879), Goldston and Ledoan (2011), citing Odlyzko, Rubinstein and Wolf, Experimental Mathematics 8 (1999).
- [Zeta function zeros, powers of primes, and quantum chaos](https://pdf.arxiv.org/pdf/nlin/0212042), Sakhr, Bhaduri and van Zyl (2003): spikes at prime powers from truncated zero sums.
- [Cramér's conjecture](https://en.wikipedia.org/wiki/Cram%C3%A9r%27s_conjecture): Cramér's model (1936), Maier's theorem, Granville's correction.
- [First Hardy–Littlewood conjecture](https://en.wikipedia.org/wiki/First_Hardy%E2%80%93Littlewood_conjecture) (1923): k-tuple densities as products over primes.
- [Parity problem](https://en.wikipedia.org/wiki/Parity_problem): Selberg (1949), Tao's formulation.
- All counts, zeros and figures computed for this doc; scripts are in the project folder under math-theory/primes.
