# Exact autocorrelation of Legendre signs on elliptic curves (Lean 4)

*Русская версия ниже.*

> **LLM-generated.** The Lean proofs and this README were written by an AI assistant (a large language model) under
> the direction of the repository owner. Lean's kernel checks every proof (no `sorry`, standard axioms only). The
> kernel does not check the surrounding claims: the novelty statement, the literature survey and the numerical
> experiments.

## The problem

Take an elliptic curve `E : y² = f(x)`, `f(x) = x³ + a₂x² + a₄x + a₆`, over a finite field `F_q` of odd characteristic.
Each point gets a sign, the quadratic character (Legendre symbol) of its `y`-coordinate:

```
ε(P) = χ(y(P)) ∈ {−1, 0, +1},     ε(O) = 0.
```

Walking along the group gives a ±1 sequence `ε(P₀), ε(P₀+G), ε(P₀+2G), …`. Sequences of this kind are studied as
pseudorandom generators built from elliptic curves. The basic question is how strongly the sign of `U` correlates with
the sign of `U + T`:

```
A(T) = Σ_{U ∈ E(F_q)} ε(U) · ε(U + T).
```

The published papers we checked (Mérai 2012, Chen 2008, Chen–Xiao 2007, Liu–Zhan–Wang 2009, Kohel–Shparlinski 2000,
and the 2023 survey by Winterhof) give only upper bounds of the form `O(√q)` or `O(√q log q)` for such sums.

## The result

**Theorem (`autocorrelation_odd`, fully proved here).** If `f` has no root in `F_q` (equivalently, `#E(F_q)` is odd),
then for every point `T = (t, y_T)`

```
A(T) = −χ(−1) · a(E_{∞,t}),      a(E_{∞,t}) = −1 − Σ_x χ((x − t) · f(x)),
```

where `a(E_{∞,t})` is the trace of Frobenius of the genus-1 curve `E_{∞,t} : w² = (x − t)·f(x)`.

In words: **the autocorrelation of the sign sequence is not just bounded. It equals, exactly, the trace of another
elliptic curve.**

We did not find this identity in the literature listed above. Its ingredients are classical (the chord formula and point
counting), so it may well be known to specialists. Treat the claim as "new as far as we could check", not as "certainly
new". In fact the identity is equivalent to an isogeny decomposition of a Prym variety that follows from classical
theory (see [Structural explanation](#structural-explanation-a-prym-decomposition) below). What may be new is only the
explicit identification of the factors and the elementary, formally verified proof.

## What it gives

- **An exact value instead of a bound.** By the Hasse bound, `|A(T)| ≤ 2√q` (proved in Lean, see
  [Hasse bound and sidelobes](#hasse-bound-and-sidelobes)). That is the
  optimal size, with no `log q` factor. As `T` varies, the values follow the Sato–Tate distribution: numerically,
  `A/√q` has moments 1, 2, 5 rather than the Gaussian 1, 3, 15.
- **A fast computation.** Summing directly over the group costs `O(q)`. The formula needs one point count, which takes
  polynomial time in `log q` with Schoof/SEA. In our Python experiment, for `q ≈ 10¹⁵` the formula took 0.03 s with
  baby-step giant-step. The estimate for direct summation is decades.
- **Testing generators.** The exact profile `T ↦ A(T)` gives an optimal matched-filter test that tells such a generator
  apart from fair coins. In our experiment the test needed about `5√N` output bits, while testing a single lag is useless.
- **What it does not do.** It reveals nothing about discrete logarithms. Secp256k1, ECDSA and Bitcoin keys are
  unaffected.

**Theorem (`autocorrelation`, the general case, also fully proved).** When `f` has roots (`E` has 2-torsion), for
every `T = (t, y_T)` with `y_T ≠ 0`:

```
A(T) = −χ(−1) · ( a(E_{∞,t}) + Σ_{f(e)=0} χ(t − e) · a(E_{e,t}) ),     E_{e,t} : w² = (x − t)·f(x)/(x − e).
```

The factor `χ(t − e) = δ_e(T)` is the 2-descent character. The usual route goes through the injectivity of the Kummer
map `E/2E → (F*/F*²)^R`, which Mathlib does not have. This proof avoids it by counting (see the sketch below). The
identity was also checked numerically on 14 859 cases (all primes 11…599, both even and odd group order).

## Structural explanation: a Prym decomposition

*This section is not formalized. The point counts are checked numerically; the geometric argument is a sketch.*

**The cover.** Let `C_T → E` be the double cover `w² = y(U)·y(U+T)`. The function `y·τ_T^*y` has odd order at exactly 8
points (the three zeros of `y`, the three zeros of `y(U+T)`, and the poles at `O` and `−T`), so `C_T` has genus 5 and

```
#C_T(F_q) = #E(F_q) + A(T),   that is,   A(T) = −a(Prym(C_T/E)),
```

where `Prym(C_T/E)` is a 4-dimensional abelian variety. The theorems above say that its trace is the sum of four
genus-1 traces. Since `autocorrelation` holds over every finite field, it holds over every `F_{q^n}`. Tate's isogeny
theorem then turns it into an isogeny over `F_q`:

```
Prym(C_T/E) ~ E_{∞,t}^{(−1)} × ∏_{Galois orbits of roots e of f} Res_{F_q(e)/F_q} E_{e,t}^{(e−t)}.
```

Here `E^{(d)}` is the quadratic twist by `d`, so `E_{∞,t}^{(−1)} : w² = (t − x)·f(x)` and
`E_{e,t}^{(e−t)} : (e − t)·w² = (x − t)·f(x)/(x − e)`, and `Res` is restriction of scalars. Conversely, the isogeny
gives back the theorem. When `f` has no root in `F_q`, the three roots form one orbit of length 3. Its restriction of
scalars has trace 0 over `F_q`, which is why only `E_{∞,t}` appears in `autocorrelation_odd`.

**Numerical check.** [`scripts/prym_lpoly_check.py`](scripts/prym_lpoly_check.py) (pure Python, about 15 s) counts
points of `C_T` over `F_{p^n}` by direct point addition and builds its L-polynomial. Separately, it computes the traces
of the genus-1 curves by direct character sums. For 12 curves (`p = 5, 7, 11, 13`, with `f` having 0, 1 or 3 roots in
`F_p`), `L_E` divides `L_{C_T}` and the quotient equals the product of the genus-1 factors coefficient by coefficient.
For `p = 5, 7` the trace over `F_{p^6}` matches the prediction from `n ≤ 5`, which confirms genus 5. Because the
theorem already holds over every finite field, this is a check of the point count `#C_T = #E + A` and of how the
twists and Weil restrictions are arranged, not an independent test of the theorem.

**Why it holds (sketch).**

1. `pointwise` gives `y(U)·y(U+T) = −(x(2U+T) − t)·(square)`. So `C_T` is birational to the pullback of the double cover
   `D : v² = −(x − t)` of `E` along `φ : U ↦ 2U + T`.
2. `D` is a bielliptic curve of genus 2, branched over `±T`. Its other elliptic quotient is `(vy)² = −(x − t)·f(x)`,
   which is `E_{∞,t}^{(−1)}`, so `Jac(D) ~ E × E_{∞,t}^{(−1)}`.
3. `φ` is étale of degree 4 with deck group `E[2]` acting by translations. So `C_T → D` is an étale Galois cover with
   group `(ℤ/2)²`; Riemann–Hurwitz checks out: `2·5 − 2 = 4·(2·2 − 2)`.
4. The Kani–Rosen relation for `(ℤ/2)²` ([Kani–Rosen 1989](https://doi.org/10.1007/BF01442878)) gives
   `Jac(C_T) ~ Jac(D) × E₁ × E₂ × E₃`. Here `E_i` is the one-dimensional Prym of the étale double cover
   `C_T/H_i → D`, and `H_i` runs over the three subgroups of order 2.
5. The subgroups `H_i` correspond to the points `(e, 0)`, and Galois permutes them as it permutes the roots `e`. The
   theorem identifies each `E_i` with a twist of `E_{e,t}`.

The decomposition itself is therefore classical. A specialist would likely see the explicit identification of the three
elliptic Pryms as a routine computation. The Lean proof does not use any of this: Mathlib has no Jacobians or Prym
varieties, which is why it counts points instead.

## Spectrum: the Fourier transform of the signs

*The identities in this section are formalized in [`EllipticSpectrum.lean`](EllipticSpectrum.lean). The bounds are
not: they need the Riemann hypothesis for curves, which Mathlib does not have. The bounds are checked numerically and
the argument for them is a sketch.*

For a character `ψ` of the finite group `E(F_q)` put

```
S(ψ) = Σ_{P ∈ E(F_q)} ε(P) · ψ(P).
```

Along a cyclic group these numbers are the discrete Fourier transform of the sign sequence, and `|S(ψ)|²` is its power
spectrum (the structure factor of the sequence).

**Formalized identities.**

- `spec_sq` (Wiener–Khinchin): `S(ψ)² = χ(−1) · Σ_T ψ(T) · A(T)`.
- `power_spectrum_odd`: if `f` has no root, `S(ψ)² = χ(−1)·A(O) − Σ_{T≠O} ψ(T) · a(E_{∞,x(T)})`. The power spectrum is
  the Fourier transform of the Frobenius traces of the curves `w² = (x − t)·f(x)`.
- `eps_root_add`: for a root `e` of `f`, `ε(P + (e,0)) = χ(−f′(e)) · ε(P)`. A shift by a 2-torsion point multiplies
  every sign by the same constant.
- `spec_eq_zero` (extinction rule): if `ψ((e,0)) ≠ χ(−f′(e))`, then `S(ψ) = 0`.

**Bounds (not formalized).** Let `R` be the number of roots of `f` in `F_q`.

| `R` | bound on `\|S(ψ)\|²` | characters forced to `S(ψ) = 0` | max found, `\|S\|²/q` |
|---|---|---|---|
| 0 | `4q` | none | 3.9996 |
| 1 | `8q` | half | 7.993 |
| 3 | `16q` | three quarters | 15.997 |

The Weil bound alone gives `16q` in all three cases, because `S(ψ)` is the trace of Frobenius on a 4-dimensional
space. On the lines that are allowed to be nonzero, `|S|²/q` is distributed as `c·x²` with `x` Sato–Tate and
`c = 1, 2, 4`: its moments are `c, 2c², 5c³`.

**Why (sketch).**

1. Let `C : w² = y` be the double cover of `E`, that is, the genus-3 curve `w⁴ = f(x)`. By `eps_root_add` the
   translation by `T_e = (e, 0)` lifts to `C`: `(P, w) ↦ (P + T_e, √(−f′(e))·w/(x(P) − e))`. The square of each lift is
   `w ↦ −w`. So `C → E/E[2]` is a Galois cover with the quaternion group `Q8`, ramified over one point.
2. `Q8` has a single irreducible representation `ρ` in which `−1` acts as `−1`; it has dimension 2. Hence the
   4-dimensional space is `ρ ⊗ M_ψ` with `dim M_ψ = 2`, and Frobenius acts as `A ⊗ B`. Here `A` normalizes `Q8` and
   acts on it as Frobenius acts on `E[2]`, and `B` has two eigenvalues of absolute value `√q`. So
   `|S(ψ)| = |tr A| · |tr B| ≤ |tr A| · 2√q`.
3. If Frobenius permutes the three roots cyclically (`R = 0`), `A` has order 3 or 6 in the binary tetrahedral group and
   `|tr A| = 1`. If it swaps two roots (`R = 1`), `|tr A|` is `√2` or `0`. If it fixes all three (`R = 3`), `A ∈ Q8` and
   `|tr A|` is `2` or `0`. The zero cases are the extinction rule.

**Numerical check.** [`scripts/spectrum_check.py`](scripts/spectrum_check.py) computes the whole spectrum (all
characters, cyclic or not) for 396 curves with `p < 12 000`, and for 9 more with `p ≈ 2·10⁵` when run with `big`.
The bounds, the vanishing lines and the moments all match the table.

A limited literature search did not find these bounds; see [Related literature](#related-literature).

### Reading it as physics

*Simulations only, pure Python. Nothing here is a statement about a real material.*

The power spectrum of a ±1 pattern is what a wave sees: it is the structure factor in diffraction, and for a weak
potential it sets the minigap widths of a superlattice and the inverse localization length.

- **Superlattice minigaps.** [`scripts/superlattice_gaps.py`](scripts/superlattice_gaps.py) takes a tight-binding chain
  with on-site potential `W·s_n` of period `N` and measures every minigap from the transfer matrix. First-order theory
  gives `width_k = 2W·|ŝ(k)|/N`, and it holds to better than 1 % at `W = 10⁻⁴`. With `g_k = width_k·√N/(2W)`, for the
  roughly 800 gaps in the middle of the band (`N ≈ 1000`):

  | sequence | max `g²` | moments of `g²` |
  |---|---|---|
  | Legendre `χ(n)` | 1.01 | 1, 1, 1 |
  | elliptic `χ(y(nG))`, `#E` odd | 3.93 (cap `4q/N` = 3.98) | 1.02, 2.03, 4.95 |
  | random signs (two samples) | 6.98 and 6.49 | 1.0, 1.9, 5.7 |

  The gap widths of the elliptic superlattice follow the Sato–Tate law and have a hard cap. Random signs have no cap:
  their largest `g²` grows like `ln N`. The Legendre sequence is flatter still, but there is one per prime length,
  while curves give many sequences for each `q` and lengths across the Hasse interval.
- **Two-dimensional arrays.** When `E(F_q) ≅ ℤ/n₁ × ℤ/n₂`, the signs form an `n₁ × n₂` array on a torus, and the
  theorem gives its autocorrelation for every shift. [`scripts/arrays_2d.py`](scripts/arrays_2d.py) builds square
  arrays `n × n` for `n = 9, 15, 21, 27` from `y² = x³ + b` over `p = n² ± n + 1`, and checks the trace formula for
  every shift by direct summation. All sidelobes are at most `2√q` (for `27 × 27`: peak 728, largest sidelobe 55) and
  `|S|² ≤ 4q`. The peak-to-sidelobe ratio is therefore about `√q/2`, which is far from perfect arrays.
- **Cross-correlation.** Between a sequence and its decimations `n ↦ ε(u·nG)`, `u = 2, 3, 5, 7`, and between two
  curves of the same order, the largest cross-correlation was 2.1 to 5.0 times `√q`. Two random sequences of that
  length give about 3.1 (median). We found no bound better than the random level here.

## Hasse bound and sidelobes

*Everything in this section is formalized in [`EllipticHasse.lean`](EllipticHasse.lean) and
[`EllipticManin.lean`](EllipticManin.lean), with no `sorry`.*

The main theorem turns `A(T)` into the trace of the genus-1 curve `E_{∞,t} : w² = (x − t)·f(x)`. To bound it one needs
the Hasse bound for that curve, and the Mathlib version used here has no Hasse bound. So it is proved here, in four
steps. Steps 1 to 3 are in `EllipticHasse.lean`, step 4 is `EllipticManin.lean`.

**1. An explicit Weierstrass model (`apInf_eq_model`, `infModel_Δ`).** For `f(t) ≠ 0` the substitution
`x = t + f(t)/v` gives

```
a(E_{∞,t}) = −Σ_v χ( v³ + f′(t)·v² + (3t + a₂)·f(t)·v + f(t)² ),
```

and the discriminant of this cubic model is `f(t)²·Δ(E)`. So `E_{∞,t}` is an elliptic curve in the same short form as
`E`, with coefficients written out.

**2. The sidelobe bound, conditional on Hasse (`autocorr_sq_le`).** Let `HasseBound F` be the statement that
`(Σ_x χ(g(x)))² ≤ 4q` for every cubic `g = x³ + c₂x² + c₄x + c₆` over `F` with nonzero discriminant. If
`HasseBound F` holds and `f` has no roots in `F`, then for every point `T ≠ O`

```
A(T)² ≤ 4q,        that is,   |A(T)| ≤ 2√q.
```

**3. The Hasse bound for `y² = x³ + b`, unconditionally (`sum_cube_char_sq_le`, `hasse_j0`).** For `b ≠ 0`,

```
(Σ_x χ(x³ + b))² ≤ 4q,        (#E(F_q) − (q + 1))² ≤ 4q    for E : y² = x³ + b.
```

The proof uses Jacobi sums from Mathlib. If `3 ∤ q − 1`, cubing is a bijection and the sum is zero. If `3 | q − 1`,
take a cubic character `χ₃`; the number of cube roots of `u` is `1 + χ₃(u) + χ₃(u)²` (`card_cube_roots`), so the sum
splits into two twisted Jacobi sums `J(χ₃, χ)` and `J(χ₃², χ)`, each of absolute value `√q`.

Part 3 does not discharge the hypothesis of part 2: for a general `t` the model in part 1 does not have complex
multiplication, even when `E` itself is `y² = x³ + b`. That is what part 4 is for.

**4. Hasse's theorem for every curve `y² = cubic` (`Manin.hasseBound`, `hasse`, `autocorr_sq_le_four_card`).** For
every elliptic curve `E : y² = x³ + a₂x² + a₄x + a₆` over a finite field of odd characteristic,

```
(#E(F_q) − (q + 1))² ≤ 4q,
```

and therefore, when `f` has no roots, `A(T)² ≤ 4q` for every `T ≠ O`, with no hypothesis left.

The proof is Manin's elementary one (1956), about 1100 lines. Over `K = F_q(t)` take the twist `f(t)·y² = f(x)`,
the points `P₀ = (t, 1)` and `Q = (t^q, f(t)^{(q−1)/2})`, and let `d(n)` be the degree of the abscissa of `Q + n·P₀`
as a rational function of `t` (the larger of the degrees of numerator and denominator in lowest terms). Then:

- `Manin.twist_step`: `d(n − 1) + d(n + 1) = 2·d(n) + 2`. For a point `P` with abscissa `A/B` the sum and product of
  the abscissas of `P ± P₀` are `S/R` and `P/R` with explicit polynomials in `A, B, t`. The triple `(R, S, P)` has
  no common factor because `f` and the numerator of the duplication formula are coprime (their resultant is the
  discriminant), and its largest degree is `2·max(deg A, deg B) + 2`. Gauss's lemma, at the finite places and at
  infinity, turns this into the statement about degrees (`Manin.ht_pair`).
- `d(0) = q` and `d(1) = q + 1 − Σ_x χ(f(x))` (`Manin.ht_base`): the fraction for the abscissa of `Q + P₀` has
  numerator of degree `2q + 1` and denominator `(t^q − t)²`, and the factor `(t − α)` cancels exactly
  `1 + χ(f(α))` times.
- Hence `d(n) = n² − s·n + q` with `s = Σ_x χ(f(x))`. It is a degree, so it is nonnegative for every integer `n`,
  which gives `s² ≤ 4q + 1`; equality is impossible because `q` is odd.

**Scope.** The theorem is for curves in the form `y² = cubic`, so characteristic 2 is not covered.

**Not new.** A Lean formalization of Hasse's theorem is not a new result. A search in December 2026 found two earlier
ones, both from November 2026; we read their descriptions and did not build or inspect their code.

- [cslib-frontier pull request 4071](https://github.com/cslib-community/cslib-frontier/pull/4071) (merged
  10 November 2026) proves the same statement by the same argument of Manin, for Mathlib's `WeierstrassCurve` over
  any finite field of odd characteristic, and also covers `ZMod 2`. It gets the recurrence from Mathlib's
  `WeierstrassCurve.addSubMap`; our proof does not use that map and derives the recurrence from explicit chord
  formulas.
- [AxiomMath/Weil](https://github.com/AxiomMath/Weil), announced on 6 November 2026 as
  [a formalization of the Weil conjectures](https://axiommath.ai/research/the-weil-conjectures-formalized-in-lean/)
  for smooth proper varieties, is far more general. Its announcement does not name an elliptic-curve corollary.

The proof here was written independently of both and is self-contained on Mathlib v4.36.0. What this repository adds
is the use of the bound: the unconditional sidelobe estimate `autocorr_sq_le_four_card`.

**What is still missing.** The spectral bounds `|S(ψ)|² ≤ 4q, 8q, 16q` need more than Hasse: the Weil bound for the
genus-3 curve `w⁴ = f(x)` twisted by characters of `E(F_q)`. That is not formalized here. Whether it can be taken
from the formalization of the Weil conjectures cited above has not been checked. With 2-torsion the general
formula `autocorrelation` together with `Manin.hasseBound` gives `|A(T)| ≤ 2(1 + R)√q`, where `R` is the number of
roots of `f`; this corollary is not written out in Lean.

## Level 3: cubic signs of the 3-division polynomial

*Nothing in this section is formalized. The statements are checked numerically; the argument is a sketch.*

The sign `χ(y)` is the quadratic character of the 2-division polynomial `ψ₂ = 2y`. The same construction one level up:
let `q ≡ 1 (mod 3)`, let `χ₃` be a cubic character of `F_q`, and let

```
ψ₃(x) = 3x⁴ + 4a₂x³ + 6a₄x² + 12a₆x + 4a₂a₆ − a₄²,     s(P) = χ₃(ψ₃(x(P))),   s(O) = 0,
A₃(T) = Σ_U s(U) · conj(s(U + T)).
```

**Claim.** If `E(F_q)` has no point of order 3, then for every `T = (t, y_T)` with `y_T ≠ 0`

```
A₃(T) = −a(E′_T),     E′_T : v³ − 3·M(u)·v = M(u)·(u² − a₂ − 3t),    M(u) = 2y_T·u + f′(t).
```

The autocorrelation of the cubic signs is again, exactly, the Frobenius trace of a genus-1 curve, this time a plane
cubic. In particular `A₃(T)` is an integer and `|A₃(T)| ≤ 2√q`.

**Why (sketch).** The three steps mirror the level-2 proof.

1. *Pointwise identity.* Let `L_T(x, y) = 2y_T·(y + y_T) + f′(t)·(x − t)` be the tangent line at `−T`. Then
   `ψ₃(U)/ψ₃(U+T) = L_T(3U + 2T) · h(U)³` for a rational function `h`. Both sides have the same divisor modulo cubes,
   and the constant is fixed by the expansion at `U = O`. So `s(U)·conj(s(U+T)) = χ₃(L_T(3U + 2T))`. This replaces the
   chord lemma.
2. *Tripling is a bijection.* Without 3-torsion `U ↦ 3U + 2T` is a bijection, so `A₃(T) = Σ_P χ₃(L_T(P))`.
3. *Point count.* The curve `w³ = L_T(P)` has genus 3. On the line through `−T` with slope `u` lie `P` and `T − P`,
   and `L_T(P)·L_T(T − P) = M(u)³`, `L_T(P) + L_T(T − P) = M(u)·(u² − a₂ − 3t)`. Hence `(P, w) ↦ (T − P, M(u)/w)` is an
   involution, `v = w + M(u)/w` is invariant, and the quotient is `E′_T`. The Jacobian is isogenous to `E × E′_T²`.

**Spectrum.** A shift by a rational point `T₃` of order 3 multiplies `s` by a constant cube root of unity, so `S(ψ)`
vanishes unless `ψ(T₃)` has the matching value. The group `Q8` of level 2 becomes the Heisenberg group of order 27:

| points of order dividing 3 in `E(F_q)` | bound on `\|S(ψ)\|²` | characters forced to `S(ψ) = 0` | max found, `\|S\|²/q` |
|---|---|---|---|
| 1 | `9q` | none | 7.90 |
| 3 | `27q` | two thirds | 22.9 |
| 9 | `81q` | eight ninths | 56.4 |

The Weil bound alone gives `81q` in every row. The bounds are a guess by analogy with level 2; the largest values found
stay well inside them, so the numbers support them only weakly.

**Numerical check.** [`scripts/level3_check.py`](scripts/level3_check.py) checks the three steps of the claim
separately on 12 curves (144 shifts, `p < 420`, `a₂ ≠ 0` included): all agree. A control curve with `3t` replaced by
`2t` agrees on 4 of the 144 shifts. The shift rule and the vanishing lines are checked on 240 curves with `p < 1300`.

Not done: the case with 3-torsion (the analogue of `autocorrelation`), shifts with `y_T = 0`, and a Lean proof. The pointwise identity involves the tripling formulas, so formalizing it by the method used for level 2
would need a new idea.

## Level n: one law for all levels

*Nothing in this section is formalized. The pointwise identity (step 1) and the constants of the explicit model are
proved below with Weierstrass sigma functions over `ℂ`, and carried to finite fields by a specialization argument
that is only sketched. Everything is also checked numerically. A self-contained write-up is in
[`NOTE.md`](NOTE.md).*

Levels 2 and 3 are two cases of one statement. Let `q ≡ 1 (mod n)`, let `χ` be a character of `F_q^×` of order `n`,
and let `ψ_n` be the `n`-division polynomial, a function on `E` with divisor `[n]^*(O) − n²·(O)`. Put

```
s(P) = χ(ψ_n(P))   (0 at O and on E[n]),          A_n(T) = Σ_U s(U) · conj(s(U + T)).
```

For `T ≠ O` let `G_T` be the function on `E` with divisor `((n−1)T) + (n−1)·(−T) − n·(O)` and leading coefficient 1
at `O`. It is `x − t` for `n = 2` and the tangent line at `−T` for `n = 3`; in general it is the function with a
pole of order `n` at `O` that vanishes to order `n − 1` at `−T`.

**Claim.** If `E(F_q)` has no point of order dividing `n` other than `O`, and `(n−1)T ≠ O`, then

```
A_n(T) = χ(−ψ_{n−1}(T)) · Σ_{V ∈ E(F_q)} χ(G_T(V)),        χ(G_T(O)) := 1.
```

For `n = 2` this is `autocorrelation_odd` (`ψ₁ = 1`), for `n = 3` it is the level-3 claim (`ψ₂ = 2y`).

**Why (sketch).**

1. *Pointwise identity.* `ψ_n(U)/ψ_n(U+T) = −ψ_{n−1}(T) · G_T(nU + (n−1)T) · h_T(U)ⁿ` for an explicit rational
   function `h_T`. Proof over `ℂ`: write `u, t` for the complex arguments of `U, T`, and use
   `ψ_n = (−1)^{n+1}·σ(nu)/σ(u)^{n²}` and
   `G_T(v) = (−1)^{n+1}·σ(v − (n−1)t)·σ(v + t)^{n−1} / (σ(v)ⁿ·σ((n−1)t)·σ(t)^{n−1})`. Substituting
   `v = nu + (n−1)t` turns the two zeros of `G_T` into `σ(nu)` and `σ(n(u+t))^{n−1}`, and everything else collects
   into an `n`-th power:
   `h_T(u) = σ(t)^{n−1}·σ(u+t)ⁿ·σ(nu + (n−1)t) / (σ(u)ⁿ·σ(n(u+t)))`. This `h_T` is elliptic in `u`, with leading
   coefficient `−ψ_{n−1}(T)/ψ_n(T)` at `O`, so it is defined over the field of `E` and `T`. Over a finite field:
   lift `E` and `T` to characteristic 0 and reduce (sketch; `(n−1)T ≠ O` keeps the reduction nonzero).
2. *Multiplication by `n` is a bijection* on `E(F_q)` when there is no `n`-torsion.
3. *Rank 2.* The cover `wⁿ = G_T` of `E` is totally ramified at `(n−1)T` and `−T` and nowhere else, so it has genus
   `n`, and the part of its `H¹` on which `μ_n` acts through `χ` has rank 2. Hence the sum is `−(α + β)` with
   `|α| = |β| = √q`: **`|A_n(T)| ≤ 2√q` at every level**, by the Weil bound.
   This is a known estimate for sums of `χ(f(P))` over a curve (Beelen–Doumen, see
   [Related literature](#related-literature)) applied to `G_T`.
4. *Reality.* `ψ_n(−P) = ±ψ_n(P)` gives `A_n(−T) = A_n(T)`, and `A_n(−T) = conj(A_n(T))` always. So `A_n(T)` is
   real, and it is an algebraic integer of the real cyclotomic field: `A_n(T) ∈ ℤ[ζ_n + ζ_n⁻¹]`.

**What is special about 2, 3, 4, 6.** `ℤ[ζ_n + ζ_n⁻¹] = ℤ` exactly for `n = 1, 2, 3, 4, 6`. At these levels
`A_n(T)` is a rational integer with `|A_n(T)| ≤ 2√q`, as at levels 2 and 3. At level 5 it lies in `ℤ[(1+√5)/2]` and
is usually irrational; both of its conjugates (the autocorrelations for `χ` and `χ²`) obey the bound `2√q`. This is
what the traces of an abelian surface with real multiplication by `√5` look like, in place of an elliptic curve.
Level 7 gives the cubic field `ℚ(ζ₇ + ζ₇⁻¹)`, level 8 gives `ℚ(√2)`. The condition is the same as in the
crystallographic restriction (`ζ_n + ζ_n⁻¹` is a rational integer); no physical link is claimed.

**An explicit model for odd `n`.** Put `c = −ψ_{n−1}(T)`, `B = −(n−2)T`, `σ(V) = (n−2)T − V`. The points `V`,
`σ(V)`, `B` lie on a line; let `u` be its slope and `u₁` the slope of the line through `B` and `−T`. Then

```
G_T(V) · G_T(σV) = κ · (u − u₁)ⁿ,        τ(u) = G_T(V) + G_T(σV) is a polynomial in u,
```

with `κ = ψ_{n−1}(T)^{n−2}/ψ_{n−2}(T)ⁿ` (again by sigma functions), so `κ·c² = λⁿ` for
`λ = ψ_{n−1}(T)/ψ_{n−2}(T)`, and `(V, w) ↦ (σV, λ(u − u₁)/w)` is an involution of `wⁿ = c·G_T(V)`. The polynomial
`τ` is monic of degree `n`. With the
Dickson polynomial `D_n(w + m/w, m) = wⁿ + (m/w)ⁿ` the quotient is the plane curve

```
D_n(v, λ·(u − u₁)) = c · τ(u).
```

For `n = 3` this is `E′_T`. Counting fibre by fibre, its number of affine points is
`q + Σ_{j=1}^{(n−1)/2} A_n^{(j)}(T) + O(1)`, where `A_n^{(j)}` is the autocorrelation for `χ^j`; for `n = 5` the sum
is the trace of `A₅(T)` from `ℚ(√5)` to `ℚ`. The bounded term comes from the points at infinity and the singular
points (the curve is singular for `n ≥ 5`); we did not work it out.

**With `n`-torsion.** The pointwise identity still holds. For `T ∉ E[n]` the sum splits over the characters of
`E(F_q)/nE(F_q)`, which suggests `|A_n(T)| ≤ 2·#E[n](F_q)·√q`; for `n = 2` this is the bound `2(1 + R)√q` above.

**Numerical check.** [`scripts/leveln_check.py`](scripts/leveln_check.py), levels 2 to 8, `p < 400`:

- the pointwise identity with `c_T = −ψ_{n−1}(T)`, the sum formula, reality and the bound `2√p` for all Galois
  conjugates hold on 100 shifts per level (10 curves each); a control with `(n−2)T` in place of `(n−1)T` holds on
  none;
- `A_n(T)` is a rational integer on all 100 shifts for `n = 2, 3, 4, 6`, and on 7, 1 and 9 of 100 for
  `n = 5, 7, 8`;
- rank 2: over `F_{p²}` the sums satisfy `(S₁² + S₂)/2 = p·conj(χ(c_T))²` on 6 shifts per level (`p < 80`);
- with `n`-torsion the pointwise identity holds on 100 shifts per level, and the largest `|A_n|/√p` found is 7.48,
  inside `2·#E[n](F_p)` in every case;
- the norm identity with `κ = ψ_{n−1}(T)^{n−2}/ψ_{n−2}(T)ⁿ` holds exactly on 30 shifts per level, `n = 3…8`; for
  `n = 3, 5, 7` the number of affine points of the Dickson model differs from `p + Σ_j A_n^{(j)}` by a number in
  `[−2, 1]`, `[−8, 5]`, `[−9, 4]`;
- on secp256k1 (`y² = x³ + 7`, a 256-bit prime) the pointwise identity holds on 200 random pairs `(U, T)` for each
  of `n = 2, 3, 6` (a separate run, not part of the script).

Not done: the details of the specialization to finite fields; the exact point count of the model (it needs the
smooth model); the model for even `n`; shifts with `(n−1)T = O`; the spectrum at level `n`; a Lean proof.

## Related literature

*A limited search (December 2026): about a dozen web queries, three papers read in full, one in part, the rest from
abstracts. "Not found" below means not found in this search. It does not mean new.*

- **Pseudorandom sequences from elliptic curves.**
  [Chen 2008](https://link.springer.com/article/10.1007/s00605-008-0520-x),
  [Chen–Xiao 2007](https://eprint.iacr.org/2007/275) and
  [Mérai 2012](https://publi.math.unideb.hu/paper/1655/download/10_5486_PMD_2012_5057.pdf) study sequences `χ(f(nG))`
  and bound their correlation measures with Weil-type estimates. From their abstracts, they give bounds, not exact
  values. We did not read the full texts.
- **Division polynomials.** Since `ψ_{2n}(P) = ψ₂(nP)·ψ_n(P)⁴` and `ψ₂ = 2y`, our sequence is
  `ε(nG) = χ(2)·χ(ψ_{2n}(G))`: the even-indexed terms of the quadratic residuosity sequence of an elliptic divisibility
  sequence. The same holds at level 3 with `χ₃(ψ_{3n}(G))`.
  [Lauter–Stange](https://arxiv.org/abs/0803.0728) pose the residuosity of `ψ_n(P)` as a hard problem related to the
  ECDLP. [Shparlinski–Stange](https://arxiv.org/abs/0912.5246) bound `Σ_n χ(ψ_n(P))·e(an/R)` by
  `O(R^{5/6} q^{1/12} (log q)^{1/3})`. Neither paper has an exact evaluation, a correlation formula, a higher-order
  character, or a Heisenberg-group argument. Shparlinski–Stange list characters of higher order as an open direction.
- **The general framework.** [Katz, "Elliptic convolution, G₂, and elliptic surfaces"](https://web.math.princeton.edu/~nmk/laumon15.pdf)
  defines exactly the transform `S(f)(Λ) = Σ_P f(P)Λ(P)` and shows (when the geometric and arithmetic groups agree)
  that these sums are distributed like traces of a compact group acting on a space whose dimension is the Euler
  characteristic: 4 for `χ(y)`, 9 for `χ₃(ψ₃)`.
  [Forey–Fresán–Kowalski](https://arxiv.org/abs/2109.11961) extend this to all commutative algebraic groups. The
  cases Katz works out are 7-dimensional with group `G₂`. The paper does not treat `χ(y)`, objects invariant under
  torsion translations, `Q8`, or exact correlation formulas. So the bounds `4q`, `8q`, `16q` say which group occurs
  for one specific object inside a known theory; we did not find that computation.
- **Decomposition of Jacobians.** The tools used in the sketches are classical
  ([Kani–Rosen 1989](https://doi.org/10.1007/BF01442878)). We did not find the curves `w⁴ = f(x)` with `Q8`, or
  `w³ = L_T` with its quotient `E′_T`, written out for this purpose.
- **A close relative.** [Yu–Wang, December 2026](https://arxiv.org/abs/2612.07706) settle a conjecture on
  Weyl–Heisenberg SICs (a problem in quantum measurement) through an identity of the same kind for the ordinary
  Legendre sequence: `Σ_x χ(x(x+1)(x+r)(x+r+1))` is, up to a constant, the Frobenius trace of a Legendre curve. Their
  sums run over `F_p`, not over the points of a curve.

- **Level n.** *A second search (December 2026): six web queries; Beelen–Doumen read in part (pages 1–11),
  Kohel–Smith and Bhakta–Shparlinski from the first sections and summaries, the rest from abstracts.*
  - *The bound is known.* [Beelen–Doumen, "Pseudorandom sequences from elliptic curves"](https://ris.utwente.nl/ws/files/298742593/ecprs.pdf),
    Proposition 3: on a curve of genus `g`, `|Σ_P χ_m(f(P))| ≤ (2g − 2 + Σ_P (1 − (r_P − 1)/(m − 1)))·√q` with
    `r_P = gcd(m, v_P(f))`. For `G_T` on `E` this is exactly `2√q`: two points with `r = 1`, and `O` with `r = n`.
    For `ψ_n(U)/ψ_n(U+T)` taken directly it would be `2n²·√q`. Their Theorem 4 already handles a function composed
    with a multiplication map. So the bound at level `n` is this proposition plus the pointwise identity.
  - *Ratios of division polynomials.* [Bhakta–Shparlinski 2025](https://arxiv.org/abs/2507.09271) bound
    `Σ_n χ(ψ_n(P))·χ(ψ_{n+h}(P))`: a shift in the index for a fixed point, not a shift of the point. Their proofs use
    products of `ψ_k(Q)/ψ_k(Q + mP)` as functions of `Q`, with a Weil-type estimate. In what we read there is no
    exact evaluation and no reduction to a function with two zeros.
    [Stange's formula for the Tate pairing](https://eprint.iacr.org/2006/392) is a ratio of the same shape for a
    torsion point; we did not read it in full.
  - *Real multiplication and Dickson polynomials are a known mechanism.*
    [Kohel–Smith 2006](https://arxiv.org/abs/math/0603505), Proposition 1 (crediting
    [Ellenberg 2001](https://people.math.wisc.edu/~ellenberg/EndJacAjour.pdf)): if a curve `C` has an automorphism
    `ζ` of prime order `p` and an involution `σ` with `σζ = ζ⁻¹σ`, then `End(Jac(C/σ))` contains
    `ℤ[ζ_p + ζ_p⁻¹]`. For the family of Tautz–Top–Verberkmoes, `y² = x(x^{2n} + t·xⁿ + 1)`, the quotient is
    `v² = D_n(u, 1) + t`. Our `wⁿ = c·G_T` with its involution is a dihedral cover of the same kind over `E` instead
    of the line. So `A_n(T) ∈ ℤ[ζ_n + ζ_n⁻¹]` and the Dickson form are instances of this mechanism. Mestre's
    families of curves with real multiplication come from covers of elliptic curves; we did not read that paper, and
    it may be closer still.
  - *For comparison.* [Jin–Ma–Xing–Zhu 2024](https://arxiv.org/abs/2407.18570) build binary sequences from elliptic
    function fields in characteristic 2 with correlation at most `(2d + 1)·⌊2√q⌋ + |t|`, `d ≥ 2`: a bound, not an
    exact value.

**Verdict.** The exact autocorrelation formulas (levels 2 and 3) and the spectral bounds were not found. At level
`n` the bound `2√q`, the real cyclotomic ring and the Dickson form all follow from known results once the pointwise
identity `ψ_n(U)/ψ_n(U+T) = −ψ_{n−1}(T)·G_T(nU + (n−1)T)·(n-th power)` is available; that identity, and the exact
formula it gives, were not found. Its proof by sigma functions is a few lines, so it may well be known to people
who work with elliptic nets. The ingredients and the surrounding theory are known, so a specialist may regard
all of this as exercises. The honest status is "not found in a limited search", and the way to settle it is to ask a
specialist.

## Status of the formalization

| Declaration | Statement | Status |
|---|---|---|
| `chord_lemma` | `x(R+S) − x(R−S) = −4·y_R·y_S/(x_R − x_S)²` | proved |
| `chord_sign` | `χ(x(R+S) − x(R−S)) = χ(−1)·χ(y_R)·χ(y_S)` | proved |
| `pointwise` | `ε(U)·ε(U+T) = χ(−1)·χ(x(2U+T) − t)` | proved |
| `sum_double_shift` | without 2-torsion, `U ↦ 2U + T` is a bijection | proved |
| `sum_xi` | `Σ_P χ(x(P) − t) = 1 + Σ_x χ((x − t)·f(x))` | proved |
| **`autocorrelation_odd`** | **main theorem, odd group order** | **proved** |
| `sum_quadratic` | `Σ_x χ(x² + bx + c) = −1` if `b² − 4c ≠ 0` | proved |
| `delta_add` | `δ_e(P + Q) = δ_e(P)·δ_e(Q)`: 2-descent character is a homomorphism | proved |
| `sum_delta`, `sum_delta_delta` | `Σ_P δ_e(P) = 0`, `Σ_P δ_e(P)δ_{e′}(P) = 0` for `e ≠ e′` | proved |
| `halfCount_eq_bfun` | `#{U : 2U = Q} = 1 + Σ_e δ_e(Q)` for every point `Q` | proved |
| **`autocorrelation`** | **main theorem, general case with 2-torsion** | **proved** |
| `eps_root_add` | `ε(P + (e,0)) = χ(−f′(e))·ε(P)` | proved |
| `spec_eq_zero` | extinction rule: `S(ψ) = 0` unless `ψ((e,0)) = χ(−f′(e))` | proved |
| `spec_sq` | `S(ψ)² = χ(−1)·Σ_T ψ(T)·A(T)` | proved |
| `power_spectrum_odd` | odd order: `S(ψ)²` is the Fourier transform of the traces `a(E_{∞,t})` | proved |
| `card_point_eq` | `#E(F_q) = q + 1 + Σ_x χ(f(x))` | proved |
| `apInf_eq_model`, `infModel_Δ` | Weierstrass model of `E_{∞,t}`; its discriminant is `f(t)²·Δ(E)` | proved |
| `autocorr_sq_le` | no roots: `A(T)² ≤ 4q` for `T ≠ O` | proved, conditional on `HasseBound F` |
| `card_cube_roots` | `#{x : x³ = u} = 1 + χ₃(u) + χ₃(u)²` | proved |
| **`sum_cube_char_sq_le`**, **`hasse_j0`** | **Hasse bound for `y² = x³ + b`** | **proved** |
| `Manin.ht_pair` | Gauss's lemma for a pair: `ht u + ht w = max(deg R, deg S, deg P)` | proved |
| `Manin.twist_step` | `ht x(P + P₀) + ht x(P − P₀) = 2·ht x(P) + 2` on the twist over `F_q(t)` | proved |
| `Manin.ht_base` | `ht x(Q + P₀) = q + 1 − Σ_x χ(f(x))` | proved |
| **`Manin.hasseBound`**, **`hasse`** | **Hasse's theorem: `(#E(F_q) − (q + 1))² ≤ 4q`, odd characteristic** | **proved** |
| **`autocorr_sq_le_four_card`** | **no roots: `A(T)² ≤ 4q` for `T ≠ O`, unconditional** | **proved** |
| bounds `\|S(ψ)\|² ≤ 4q, 8q, 16q` | need the Weil bound for a genus-3 curve with character twists | **not formalized**, numerical only |

The group law, the points and the curve equation all come from Mathlib (`WeierstrassCurve.Affine.Point`). The file
defines nothing beyond the signs `ε`, `ξ` and the two trace sums.
The rows from `eps_root_add` to `power_spectrum_odd` are in `EllipticSpectrum.lean`, the rows from `card_point_eq`
to `hasse_j0` are in `EllipticHasse.lean`, the rows from `Manin.ht_pair` to `autocorr_sq_le_four_card` are in
`EllipticManin.lean`, the rest in `EllipticLegendre.lean`.

`#print axioms` for `autocorrelation_odd` and for `autocorrelation` gives `[propext, Classical.choice, Quot.sound]`,
the standard axioms of Lean. The same holds for the four theorems of `EllipticSpectrum.lean`, for the theorems of
`EllipticHasse.lean` (`infModel_Δ` needs only `[propext, Quot.sound]`) and for `Manin.hasseBound`, `hasse` and
`autocorr_sq_le_four_card` in `EllipticManin.lean`. There is no `sorry` in any of the four files.

## Building

```bash
lake exe cache get
lake build
```

Checked with Lean `v4.36.0` and Mathlib `v4.36.0`.

`lake build` builds `EllipticLegendre`, `EllipticSpectrum`, `EllipticHasse` and `EllipticManin`. The numerical scripts need only Python 3:

```bash
python3 scripts/spectrum_check.py
```

```bash
python3 scripts/superlattice_gaps.py
```

```bash
python3 scripts/arrays_2d.py
```

```bash
python3 scripts/level3_check.py
```

```bash
python3 scripts/leveln_check.py
```

## Proof sketch

1. **Chord lemma.** Put `R = U + T` and `S = U`. Then `x(R+S) − x(R−S) = x(2U+T) − t = −4·y_R·y_S/(x_R − x_S)²`. Taking
   `χ` of both sides turns the product of two signs into one character value: `ε(U)ε(U+T) = χ(−1)·χ(x(2U+T) − t)`. The
   degenerate points `U ∈ {O, −T}` and `2U + T = O` are checked separately.
2. **Doubling is a bijection.** Without roots of `f` there are no points of order 2, so `U ↦ 2U + T` is injective, and on a
   finite group it is a bijection. Hence `A(T) = χ(−1) · Σ_P χ(x(P) − t)`.
3. **Point count.** Over each `x` lie `1 + χ(f(x))` points, and `Σ_x χ(x − t) = 0`. Hence
   `Σ_P χ(x(P) − t) = 1 + Σ_x χ((x − t)·f(x)) = −a(E_{∞,t})`.

**General case.** Doubling is no longer a bijection, so we count its fibers.

4. **`δ_e` is a homomorphism.** If `P`, `Q`, `−(P+Q)` lie on the line `y = ℓ(x)`, then `f(x) − ℓ(x)² = ∏(x − xᵢ)`.
   At `x = e` this gives `∏(xᵢ − e) = ℓ(e)²`, a square. The translation by the 2-torsion point `(e, 0)` is handled by
   `(x(P + (e,0)) − e)(x(P) − e) = f′(e)`.
5. **Three character sums.** `Σ_P δ_e(P) = 0` and `Σ_P δ_e(P)δ_{e′}(P) = 0` reduce to `Σ_x χ(quadratic) = −1`. That
   lemma is proved by counting points on the hyperbola `y² = x² − d`, which correspond to the `q − 1` solutions of `uv = d`.
6. **Fibers of doubling.** Put `a(Q) = #{U : 2U = Q}` and `b(Q) = 1 + Σ_e δ_e(Q)`. Then
   `Σ a² = Σ ab = Σ b² = #E · (1 + #R)`, so `Σ (a − b)² = 0` and `a = b` everywhere. This replaces the injectivity of the
   Kummer map.
7. **Assembly.** `Σ_U ξ(2U + T) = Σ_Q b(Q)·ξ(Q + T) = S₁ + Σ_e δ_e(T)·S_e`, where `S₁ = −a(E_{∞,t})` and
   `S_e = Σ_P δ_e(P)ξ(P) = −a(E_{e,t})`.

---

## Русская версия

> **Сгенерировано LLM.** Доказательства на Lean и этот README написаны ИИ-ассистентом (большой языковой моделью) под
> руководством владельца репозитория. Ядро Lean проверяет каждое доказательство (без `sorry`, только стандартные
> аксиомы). Сопутствующие утверждения ядро не проверяет: новизну, обзор литературы и численные эксперименты.

**Задача.** Для эллиптической кривой `y² = f(x)` над конечным полем нечётной характеристики каждой точке сопоставляется
знак `ε(P) = χ(y(P))`, символ Лежандра её ординаты. Вопрос: насколько знак точки `U` связан со знаком `U + T`, то есть
чему равна автокорреляция `A(T) = Σ_U ε(U)·ε(U+T)`. В просмотренной литературе (Мерай, Чен, Чен–Сяо, Лю–Чжань–Ван,
Кохель–Шпарлинский, обзор Винтерхофа) для таких сумм есть только верхние оценки.

**Результат (доказан в Lean полностью, без `sorry`).** Если у `f` нет корней (порядок группы нечётный), то

```
A(T) = −χ(−1) · a(E_{∞,t}),     E_{∞,t} : w² = (x − t)·f(x).
```

Автокорреляция в точности равна следу Фробениуса другой кривой рода 1.

**Что это даёт.**
- Точное значение вместо оценки: `|A(T)| ≤ 2√q` по Хассе, без множителя `log q` (доказано в Lean, см. ниже).
- Распределение по Сато–Тейту.
- Вычисление за доли секунды вместо прямой суммы по всей группе.
- Оптимальный тест для генераторов на эллиптических кривых.

К дискретному логарифму и безопасности Bitcoin формула отношения не имеет.

**Общий случай** (у `f` есть корни) тоже доказан:
`A(T) = −χ(−1)·( a(E_{∞,t}) + Σ_{f(e)=0} χ(t − e)·a(E_{e,t}) )`.
Инъективность отображения Куммера, которой нет в Mathlib, заменена подсчётом. Число решений `2U = Q` равно
`1 + Σ_e δ_e(Q)`: сумма квадратов разностей двух сторон равна нулю.

**Структурное объяснение (не формализовано).** Пусть `C_T → E` — двойное накрытие `w² = y(U)·y(U+T)` рода 5. Тогда
`#C_T = #E + A(T)`, то есть `A(T) = −a(Prym(C_T/E))`. Теорема верна над любым конечным полем, поэтому по теореме Тейта
она равносильна изогении
`Prym(C_T/E) ~ E_{∞,t}^{(−1)} × ∏_{орбиты корней e} Res E_{e,t}^{(e−t)}` (подкрутки на −1 и на `e − t`).
Геометрическая причина: по `pointwise` кривая `C_T` получается подъёмом биэллиптической кривой рода 2
`v² = −(x − t)` вдоль `U ↦ 2U + T`. Это неразветвлённое накрытие с группой `E[2] ≅ (ℤ/2)²`, и к нему применима теорема
Кани–Розена. Скрипт [`scripts/prym_lpoly_check.py`](scripts/prym_lpoly_check.py) сравнивает L-многочлены: на 12
кривых (`p = 5, 7, 11, 13`, все типы корней) они совпали.

**Спектр (тождества доказаны в [`EllipticSpectrum.lean`](EllipticSpectrum.lean), оценки не формализованы).** Для
характера `ψ` группы точек положим `S(ψ) = Σ_P ε(P)·ψ(P)`. Доказано: `S(ψ)² = χ(−1)·Σ_T ψ(T)·A(T)`; при нечётном
порядке группы спектр мощности есть преобразование Фурье следов `a(E_{∞,t})`; сдвиг на точку 2-кручения `(e,0)` умножает
все знаки на `χ(−f′(e))`, откуда правило погасания `S(ψ) = 0` при `ψ((e,0)) ≠ χ(−f′(e))`.

Оценки: `|S(ψ)|² ≤ 4q`, `8q`, `16q` при числе корней `f`, равном 0, 1, 3, тогда как оценка Вейля даёт `16q` во всех
случаях. Причина (набросок): накрытие `w⁴ = f(x)` над `E/E[2]` имеет группу Галуа `Q8`, поэтому четырёхмерное
пространство распадается как `ρ ⊗ M` с двумерным `M`. Проверено численно на 396 кривых (`p < 12 000`) и ещё на 9 при
`p ≈ 2·10⁵`. Для доказательства в Lean нужна оценка Вейля для кривых, которой в Mathlib нет.

**Граница Хассе и боковые лепестки (доказано в [`EllipticHasse.lean`](EllipticHasse.lean) и
[`EllipticManin.lean`](EllipticManin.lean), без `sorry`).** У кривой `E_{∞,t}` при `f(t) ≠ 0` есть явная модель
Вейерштрасса `y² = v³ + f′(t)v² + (3t + a₂)f(t)v + f(t)²` с дискриминантом `f(t)²·Δ(E)`. Теорема Хассе доказана для
всех эллиптических кривых вида `y² = кубика` над конечным полем нечётной характеристики:
`(#E(F_q) − (q + 1))² ≤ 4q` (`hasse`). Отсюда безусловно: если у `f` нет корней, то `A(T)² ≤ 4q` для всех `T ≠ O`
(`autocorr_sq_le_four_card`). Доказательство — элементарное рассуждение Манина: над `F_q(t)` берётся подкрутка
`f(t)·y² = f(x)`, точки `P₀ = (t, 1)` и `Q = (t^q, f(t)^{(q−1)/2})`, и степень `d(n)` абсциссы `Q + n·P₀` оказывается
равной `n² − s·n + q`, где `s = Σ_x χ(f(x))`; степень неотрицательна, откуда `s² ≤ 4q`. Отдельно, через суммы Якоби,
доказан случай `y² = x³ + b`. Характеристика 2 не покрыта. Спектральные оценки `4q`, `8q`, `16q` требуют оценки Вейля
для кривой рода 3 с подкруткой характерами; этого здесь нет.

Сама формализация теоремы Хассе в Lean не нова. Поиск в декабре 2026 года нашёл две более ранние работы, обе за
ноябрь 2026 года: [cslib-frontier, pull request 4071](https://github.com/cslib-community/cslib-frontier/pull/4071)
(та же теорема тем же рассуждением Манина) и [AxiomMath/Weil](https://github.com/AxiomMath/Weil) (гипотезы Вейля для
гладких собственных многообразий). Их код мы не собирали и не читали, только описания. Доказательство здесь написано
независимо; новым в этом репозитории остаётся применение оценки к боковым лепесткам.

**Физическое прочтение (только симуляции).** Спектр мощности узора из ±1 — это структурный фактор. В цепочке сильной
связи с периодом `N` ширины минищелей равны `2W·|ŝ(k)|/N`; для эллиптической последовательности они распределены по
Сато–Тейту и ограничены сверху, у случайной границы нет, у Лежандра все щели одинаковы
([`scripts/superlattice_gaps.py`](scripts/superlattice_gaps.py)). При `E(F_q) ≅ ℤ/n₁ × ℤ/n₂` получаются двумерные
массивы с точно известной автокорреляцией, все боковые лепестки не больше `2√q`
([`scripts/arrays_2d.py`](scripts/arrays_2d.py)). Взаимная корреляция разных последовательностей оказалась на уровне
случайной.

**Уровень 3 (не формализовано, проверено численно).** Знак `χ(y)` — это квадратичный характер многочлена 2-деления.
Уровнем выше: `s(P) = χ₃(ψ₃(x(P)))`, кубический характер многочлена 3-деления, `q ≡ 1 (mod 3)`. Если в `E(F_q)` нет
точек порядка 3, то для `T = (t, y_T)`, `y_T ≠ 0`, автокорреляция снова в точности равна следу кривой рода 1:
`A₃(T) = −a(E′_T)`, где `E′_T : v³ − 3M(u)v = M(u)(u² − a₂ − 3t)`, `M(u) = 2y_T·u + f′(t)`. Роль леммы о хорде играет
тождество `ψ₃(U)/ψ₃(U+T) = L_T(3U + 2T)·(куб)`, где `L_T` — касательная в точке `−T`. Проверено на 12 кривых и 144
сдвигах ([`scripts/level3_check.py`](scripts/level3_check.py)). Спектр устроен так же, как на уровне 2, с группой
Гейзенберга порядка 27 вместо `Q8`: правила погасания выполняются точно на 240 кривых, границы `9q`, `27q`, `81q`
остаются гипотезой.

**Уровень n (не формализовано, проверено численно).** Уровни 2 и 3 — частные случаи одного закона. Пусть
`q ≡ 1 (mod n)`, `χ` — характер порядка `n`, `s(P) = χ(ψ_n(P))`, где `ψ_n` — многочлен `n`-деления. Пусть `G_T` —
функция на `E` с дивизором `((n−1)T) + (n−1)·(−T) − n·(O)`: при `n = 2` это `x − t`, при `n = 3` — касательная в
точке `−T`. Если в `E(F_q)` нет `n`-кручения и `(n−1)T ≠ O`, то
`A_n(T) = χ(−ψ_{n−1}(T)) · Σ_V χ(G_T(V))`. Накрытие `wⁿ = G_T` разветвлено ровно в двух точках, поэтому сумма равна
`−(α + β)` с `|α| = |β| = √q`, и `|A_n(T)| ≤ 2√q` на любом уровне. Автокорреляция вещественна и лежит в
`ℤ[ζ_n + ζ_n⁻¹]`. Это кольцо равно `ℤ` только при `n = 2, 3, 4, 6`: на этих уровнях `A_n(T)` — целое число, как след
эллиптической кривой. На уровне 5 значения лежат в `ℤ[(1+√5)/2]` и обычно иррациональны, оба сопряжённых не
превосходят `2√q` — так выглядят следы абелевой поверхности с вещественным умножением. Для нечётных `n` есть явная
модель фактор-кривой через многочлены Диксона, `D_n(v, λ(u − u₁)) = c·τ(u)`; при `n = 3` это `E′_T`. Проверено на
уровнях 2–8 ([`scripts/leveln_check.py`](scripts/leveln_check.py)): поточечное тождество, формула суммы,
вещественность и оценка на 100 сдвигах на уровень, ранг 2 над `F_{p²}`. Поточечное тождество
`ψ_n(U)/ψ_n(U+T) = −ψ_{n−1}(T)·G_T(nU + (n−1)T)·h_T(U)ⁿ` доказано над `ℂ` через сигма-функции Вейерштрасса; переход
к конечным полям намечен, но не выписан. Константы модели Диксона тоже явные: `λ = ψ_{n−1}(T)/ψ_{n−2}(T)`. Точное
число точек модели не выведено. Короткое изложение — в [`NOTE.md`](NOTE.md).

**Литература (ограниченный поиск, декабрь 2026).** Точных формул автокорреляции (уровни 2 и 3) и спектральных оценок
найти не удалось. Работы о псевдослучайных последовательностях на эллиптических кривых (Чен, Чен–Сяо, Мерай) дают
оценки, а не точные значения. Наша последовательность совпадает с чётными членами последовательности квадратичных
вычетов многочленов деления: `ε(nG) = χ(2)·χ(ψ_{2n}(G))`; для неё у Шпарлинского–Стэндж есть только оценка
`O(R^{5/6} q^{1/12} (log q)^{1/3})`. Общая теория таких сумм построена Кацем (эллиптическая свёртка) и
Фореем–Фресаном–Ковальским, но случай `χ(y)` с группой `Q8` там не разобран. Для уровня `n` оценка
`2√q`, кольцо `ℤ[ζ_n + ζ_n⁻¹]` и модель через многочлены Диксона следуют из известных результатов (Билен–Думен;
Элленберг, Коэл–Смит), как только есть поточечное тождество
`ψ_n(U)/ψ_n(U+T) = −ψ_{n−1}(T)·G_T(nU + (n−1)T)·(n-я степень)`; само это тождество и точную формулу найти не удалось.
Подробности и ссылки — в разделе [Related literature](#related-literature). «Не найдено» не означает «ново».

Новизна заявлена только в пределах проверенных источников. Само разложение следует из классической теории; новым может
быть лишь явное отождествление сомножителей и элементарное доказательство, проверенное в Lean.
