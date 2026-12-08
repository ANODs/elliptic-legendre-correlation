# Exact autocorrelation of Legendre signs on elliptic curves (Lean 4)

*Русская версия ниже.*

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

- **An exact value instead of a bound.** By the Hasse bound (not formalized here), `|A(T)| ≤ 2√q`. That is the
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

We did not search the literature for these bounds. Sums of this type belong to Katz's theory of elliptic convolution,
and the `Q8` structure of `w⁴ = f(x)` looks classical, so treat them as "probably known to specialists".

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

## Ambiguity function

*Not formalized. The exact formula below follows in a few lines from lemmas that are proved in Lean, but the formula
itself is not in the Lean files. The bound needs Weil's theorem (the Riemann hypothesis for curves over finite fields),
which Mathlib does not have. Everything is checked numerically.*

Shift the sign function by a point `T` and modulate it by a character `ψ` of the group `E(F_q)`:

```
Amb(T, ψ) = Σ_{U ∈ E(F_q)} ε(U) · ε(U + T) · ψ(U).
```

For `ψ = 1` this is the autocorrelation `A(T)`. When `E(F_q)` is cyclic of order `N` with generator `G`, it is the
discrete periodic ambiguity function of the sequence `s(n) = ε(nG)`,

```
Amb(a, b) = Σ_{n mod N} s(n) · s(n + a) · e^{2πi·bn/N} = ⟨s, Xᵃ Zᵇ s⟩   up to a phase,
```

the overlaps of `s` with its images under the `N²` shift-and-modulation (Weyl–Heisenberg) operators. In radar terms
it is the response to a delay `a` and a Doppler shift `b`.

**Proposition.** Let `T = (t, y_T)` with `y_T ≠ 0`, and let `ξ_t(P) = χ(x(P) − t)`, `ξ_t(O) = 1`. Then

```
Amb(T, ψ) = χ(−1) · Σ_{φ : φ² = ψ} φ(T)⁻¹ · W(t, φ),        W(t, φ) = Σ_{P ∈ E(F_q)} ξ_t(P) · φ(P).
```

The sum runs over the characters `φ` of `E(F_q)` whose square is `ψ`. Each `W(t, φ)` is a real number and
`|W(t, φ)| ≤ 2√q`.

A character has either no square root or exactly `1 + R` of them, where `R` is the number of roots of `f` in `F_q`.
So the proposition gives:

- **Odd group order (`R = 0`).** The only square root is `φ = ψ^{(N+1)/2}`, hence
  `|Amb(T, ψ)| = |W(t, φ)| ≤ 2√q` for every `T ≠ O` and every `ψ`. On the remaining line, `Amb(O, ψ) = −1` for
  `ψ ≠ 1`. All `N² − 1` off-peak values are at most `2√q`, against the peak `Amb(O, 1) = N − 1`. The group does not
  have to be cyclic.
- **With 2-torsion (`R > 0`).** For `T` outside the 2-torsion, `|Amb(T, ψ)| ≤ 2(1 + R)√q`, and `Amb(T, ψ) = 0` when
  `ψ` is not a square. But at `T_e = (e, 0)` the signs repeat up to a constant (`eps_root_add`), so
  `|Amb(T_e, 1)| = N − 1 − R`: the ambiguity function has full-height peaks and is not flat.

For `ψ = 1` the square roots are `1` and the 2-descent characters `δ_e`, with `W(t, 1) = −a(E_{∞,t})` and
`W(t, δ_e) = −a(E_{e,t})`: the proposition becomes the theorem `autocorrelation`. For other `ψ` the numbers `W(t, φ)`
are no longer traces of elliptic curves over `F_q`; they are traces of Frobenius on two-dimensional pieces of a larger
Jacobian (step 4 below).

**Results** ([`scripts/ambiguity_check.py`](scripts/ambiguity_check.py), the whole ambiguity function computed
directly, one FFT per shift). The last column is `max |⟨v, D v⟩| · √(N+1)` for the unit vector `v = s/|s|` over the
`N² − 1` nontrivial Weyl–Heisenberg operators `D`. It equals 1 for a SIC fiducial, and for every unit vector the root
mean square of these overlaps is exactly `1/√(N+1)`.

| sequence or array | lengths | max `\|Amb\|/√q` off the peak | max overlap / SIC value |
|---|---|---|---|
| elliptic, cyclic, `N` prime (9 curves) | `N` = 97 … 2083 | 1.99993 (cap 2) | 1.93 … 2.07 |
| elliptic, cyclic, `N` composite (10 curves) | `N` = 111 … 3043 | 1.99997 (cap 2) | 1.93 … 2.12 |
| elliptic, cyclic, 80 random curves | `p` = 31 … 293 | 1.9997 (cap 2) | |
| elliptic, non-cyclic odd order (7 arrays) | `9×9` … `3×315` | 1.9997 (cap 2) | 1.93 … 2.08 |
| elliptic with 2-torsion, shift by a 2-torsion point | `N` = 196 … 1014 | 13.2 … 32.1, equal to `(N−1−R)/√q` | |
| elliptic with 2-torsion, all other shifts | same | 3.92 (`R = 1`, cap 4), 6.32 (`R = 3`, cap 8) | |
| Legendre `χ(n)` | `N = p` = 307, 1009, 2003 | 1.988 (cap 2) | 1.97 … 2.00 |
| Björck | `N = p` = 307, 1009 | 2.081 (cap `2 + 4/√p`) | 1.98 … 2.08 |
| Alltop `e^{2πi·n³/p}` | `N = p` = 307, 1009 | exactly 1 | 1.000 … 1.002 |
| random signs (12 samples) | `N` = 307, 1009 | 2.98 … 3.82, no cap | 3.0 … 3.8 |

For the curves of odd order the script also checks, on every curve: the termwise identity of step 1 for every `U`
and every shift; the formula of the proposition and the reality of `W` on a sample of shifts (error below `10⁻⁹`);
and the first moment, which is exact: the mean of `|Amb(T, ψ)|²` over `T ≠ O` and all `ψ` is `N − 2`. The moments of
`|Amb|²/q` are 1.013, 2.04, 5.12 at `p = 3001` and 0.976, 1.93, 4.78 on average over the 80 small curves. The
Sato–Tate law predicts 1, 2, 5. That `W(t, φ)/√q` follows the Sato–Tate law is a numerical observation, not a proof.

**Why.**

1. *Termwise identity.* `pointwise` (proved in Lean) says `ε(U)·ε(U+T) = χ(−1)·ξ_t(2U + T)` for every `U`.
2. *Change of variable.* If the order is odd, `U ↦ P = 2U + T` is a bijection (`sum_double_shift`), and
   `ψ(U) = φ(2U) = φ(P)·φ(T)⁻¹`. This gives the formula with one term. In general the number of `U` with `2U = Q` is
   `1 + Σ_e δ_e(Q)` (`halfCount_eq_bfun`), each `δ_e` is a character (`delta_add`), and the characters `φ·δ_e` are
   exactly the other square roots of `ψ`. If `ψ` has no square root it is nontrivial on the 2-torsion, and the sum
   over each fibre of doubling vanishes.
3. *Reality.* `P ↦ −P` preserves `ξ_t` and conjugates `φ`, so `W(t, φ)` equals its own conjugate.
4. *The bound.* `P ↦ ξ_t(P)·φ(P)` is a character of finite order on the divisors of `E`. The factor `φ` is
   unramified: it comes from the unramified cover `Frobenius − 1 : E → E` with group `E(F_q)`. The factor `χ(x − t)`
   is ramified exactly at `T` and `−T`, because `div(x − t) = (T) + (−T) − 2(O)`. So the conductor has degree 2, and
   by Weil the L-function is a polynomial of degree `2g − 2 + 2 = 2` whose inverse roots `α, β` have absolute value
   `√q`. Its linear coefficient is `W(t, φ) = −(α + β)`. This is the setting of Propositions 1 and 2 of
   Kohel–Shparlinski (2000), who state the resulting bound for additive characters.
   Geometrically: pull the genus-2 curve `v² = x − t` back along `Frobenius − 1`. The result has genus `N + 1`, the
   group `E(F_q)` acts on it, and `W(t, φ)` is minus the trace of Frobenius on the part of its `H¹` where `E(F_q)`
   acts through `φ` and `v ↦ −v` acts as `−1`. That part is two-dimensional. For `φ = 1` it is `E_{∞,t}`.

Step 2 is what makes the constant small. Applied directly to `χ(y(U)·y(U+T))·ψ(U)`, the same Weil argument sees a
conductor of degree 8 (the eight points over which `C_T` ramifies) and gives `8√q`. The lemma usually quoted in the
elliptic-curve sequence literature, `|Σ ω(P)·χ(g(P))| ≤ 2·deg(g)·√q`, gives `12√q`. The substitution `P = 2U + T`
splits that 8-dimensional space into four planes, one for each square root of `ψ` over the algebraic closure, and
only `1 + R` of them are defined over `F_q`. This is the Prym decomposition above, twisted by `ψ`.

**What is proved and what is not.**

| statement | status |
|---|---|
| termwise identity, doubling bijection, fibres of doubling | proved in Lean (`pointwise`, `sum_double_shift`, `halfCount_eq_bfun`) |
| the formula of the proposition, `W` real, mean of `\|Amb\|²` equal to `N − 2` | short paper proof from the Lean lemmas; not formalized; checked numerically |
| `\|W(t, φ)\| ≤ 2√q`, hence `\|Amb\| ≤ 2√q` for odd order | paper proof that cites Weil's theorem; not formalized; checked numerically |
| Sato–Tate distribution of `W(t, φ)/√q`, and that the constant 2 is approached | numerical only |

**Lengths.** The construction needs a cyclic group `E(F_q)` of odd order `N`. For a prime `p ≥ 5` every odd `N` with
`|N − p − 1| < 2√p` occurs (Deuring for the order, Rück for the cyclic structure; cited, not re-proved here). The
script checks that every odd `N` from 3 to `10⁶` lies in such an interval for at least two primes. For all odd `N`
this is the question of primes in intervals of length about `4√N`, which is open. Replacing the single zero `s(0)` by
`±1` gives a genuinely binary sequence and changes each value by at most 2, so `|Amb| ≤ 2√q + 2 ≤ 2√N + 4`.

**Comparison with known sequences.** The literature search was done with web sources. Chen (2008), Chen–Li–Xiao
(2006), Perret (1991) and Alltop (1980) were read only through restatements in other papers.

- *Alltop's cubic-phase sequence* (prime `N ≥ 5`, `N`-th roots of unity): `|Amb| = √N` for every nonzero delay and 0
  on the Doppler axis. This is twice as flat as ours and essentially at the lower bound. It needs a prime length and
  a complex alphabet.
- *Legendre sequence.* [Benedetto–Benedetto–Woodworth 2012](https://arxiv.org/abs/1107.1887), Theorem 3.4:
  `e^{−πi·mn/p}·A_p(χ)[m, n]` is real and at most `2/√p` in absolute value, by Weil's bound for Kloosterman sums.
  **Our proposition is the elliptic-curve analogue of this theorem, with the same constant 2 and the same shape**
  (an explicit phase times a real sum of Weil degree 2). The same bound `2√p` appears for the oscillator system of
  [Gurevich–Hadani–Sochen 2008](https://arxiv.org/abs/0808.1495) and for the family of
  [Wang–Gong 2011](https://arxiv.org/abs/0812.4487), which contains the Legendre sequence. All of these have prime
  length `p`.
- *Björck sequences* (prime `p`, two or three complex values): `|Amb| < 2√p + 4` (the same paper, Theorem 3.8).
- *m-sequences and their relatives.* [Ding–Feng–Feng–Zhang 2013](https://arxiv.org/abs/1112.0383), Theorem 19:
  `ζ_p^{Tr(γⁱ)}` of length `q − 1` has `|Amb| = √q` off the axes. For `p = 2` this is a binary ±1 sequence of length
  `2^m − 1` that is twice as flat as ours.
- *Elliptic-curve sequences.* Chen (2008), Chen–Li–Xiao (2006) and
  [Mérai (2012)](https://publi.math.unideb.hu/paper/1655/download/10_5486_PMD_2012_5057.pdf) take the Legendre
  symbol of a general function `g(nG)` and bound the well-distribution and correlation measures by
  `O(√q·log q)`. Twisted complete sums of our type appear inside those proofs, bounded by `2·deg(g)·√q`. We found no
  paper that states a bound or a formula for the ambiguity function of an elliptic-curve sequence.
- *Lower bound.* For a ±1 sequence, `Σ_b |Amb(a, b)|² = N²` for every `a ≠ 0`, so `max |Amb| ≥ √N`. Our bound is
  within a factor 2 of this, like Legendre and Björck.

So the bound `O(√q)` for these sums was within reach of known lemmas with constant 8 or 12. What we did not find is
the reduction of step 2, the resulting exact formula, and the constant 2. Given how close it is to the Legendre case,
a specialist may regard it as a routine extension. What the construction adds in practice is the range of lengths:
real sequences with entries `±1` (and one zero) of every odd length checked, prime or composite, and two-dimensional
arrays, where the constructions above exist only for lengths `p`, `q − 1` or `p^n − 1`. We found no other
construction with `max |Amb| ≤ c·√N` for arbitrary composite `N`; this is the absence of a search result, not a
theorem. For a fixed prime length the sequences above are as good or better.

**Relation to SIC-POVMs (Zauner's conjecture).** A SIC fiducial is a unit vector whose `N² − 1` overlaps all equal
`1/√(N+1)`. Ours are bounded by `2√q/(N − 1) ≈ 2/√N`: at most twice the SIC value, with the right mean square,
but spread over `[0, 2]` by the Sato–Tate law instead of being equal, and with `N − 1` of them (the line `T = O`)
equal to `1/(N − 1)`. So this is not a SIC and not a step towards Zauner's conjecture. That conjecture is approached
by different means: [Appleby–Flammia–Kopp](https://arxiv.org/abs/2501.03970) derive it in every dimension from the
Stark conjectures and one further conjecture of their own. The nearest point of contact is
[Yu–Wang](https://arxiv.org/abs/2612.07706): a fiducial with two phases placed by the Legendre symbol exists in
prime dimension `p` only for `p = 3, 7, 19`, because the overlaps are governed by Frobenius traces of Legendre
elliptic curves and these cannot all have the required absolute value. The same mechanism is at work here: our
overlaps are Frobenius traces, and traces spread out.

**По-русски.** Функция неопределённости `Amb(T, ψ) = Σ_U ε(U)·ε(U+T)·ψ(U)` — это перекрытия знаковой
последовательности со всеми её сдвигами и модуляциями (группа Вейля–Гейзенберга). При `y_T ≠ 0` она равна
`χ(−1)·Σ_{φ²=ψ} φ(T)⁻¹·W(t, φ)`, где `W(t, φ) = Σ_P χ(x(P) − t)·φ(P)` — вещественное число, `|W| ≤ 2√q`. При
нечётном порядке группы квадратный корень из `ψ` один, поэтому все `N² − 1` боковых значений не больше `2√q`
(пик равен `N − 1`); группа может быть и нециклической. При наличии 2-кручения сдвиг на точку порядка 2 даёт пик
полной высоты, и функция не плоская. Формула получается в несколько строк из лемм, доказанных в Lean (`pointwise`,
`sum_double_shift`, `halfCount_eq_bfun`), но сама в Lean не записана; оценка `2√q` — это теорема Вейля для
L-функции степени 2, она не формализована. Распределение `W/√q` по Сато–Тейту — только численное наблюдение.
Скрипт [`scripts/ambiguity_check.py`](scripts/ambiguity_check.py) считает всю функцию напрямую: 19 циклических
кривых с `N` от 97 до 3043 (простые и составные), ещё 80 малых, 7 нециклических; максимум `|Amb|/√q` равен 1.99997.
Сравнение: это аналог теоремы Бенедетто–Бенедетто–Вудворта для последовательности Лежандра (та же константа 2), а
оценка `O(√q)` с константой 8 или 12 следовала из известных лемм. Последовательность Олтопа и двоичные
m-последовательности вдвое более плоские, но существуют только для длин `p` и `2^m − 1`. Наши длины — все проверенные
нечётные `N` (до `10⁶`), включая составные. К гипотезе Цаунера результат отношения не имеет: у SIC все перекрытия
равны `1/√(N+1)`, у нас они лишь не больше примерно удвоенного этого значения и разбросаны по закону Сато–Тейта.
Работ, где оценивалась бы функция неопределённости последовательности на эллиптической кривой, поиск не нашёл.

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
| bounds `\|S(ψ)\|² ≤ 4q, 8q, 16q` | need the Riemann hypothesis for curves | **not formalized**, numerical only |

The group law, the points and the curve equation all come from Mathlib (`WeierstrassCurve.Affine.Point`). The file
defines nothing beyond the signs `ε`, `ξ` and the two trace sums.
The last four proved rows are in `EllipticSpectrum.lean`, the rest in `EllipticLegendre.lean`.

`#print axioms` for `autocorrelation_odd` and for `autocorrelation` gives `[propext, Classical.choice, Quot.sound]`,
the standard axioms of Lean. The same holds for the four theorems of `EllipticSpectrum.lean`. There is no `sorry` in
either file.

## Building

```bash
lake exe cache get
lake build
```

Checked with Lean `v4.36.0` and Mathlib `v4.36.0`.

`lake build` builds `EllipticLegendre` and `EllipticSpectrum`. The numerical scripts need only Python 3:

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
python3 scripts/ambiguity_check.py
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
- Точное значение вместо оценки: `|A(T)| ≤ 2√q` по Хассе, без множителя `log q`.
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
`p ≈ 2·10⁵`. Для доказательства в Lean нужна гипотеза Римана для кривых, которой в Mathlib нет.

**Физическое прочтение (только симуляции).** Спектр мощности узора из ±1 — это структурный фактор. В цепочке сильной
связи с периодом `N` ширины минищелей равны `2W·|ŝ(k)|/N`; для эллиптической последовательности они распределены по
Сато–Тейту и ограничены сверху, у случайной границы нет, у Лежандра все щели одинаковы
([`scripts/superlattice_gaps.py`](scripts/superlattice_gaps.py)). При `E(F_q) ≅ ℤ/n₁ × ℤ/n₂` получаются двумерные
массивы с точно известной автокорреляцией, все боковые лепестки не больше `2√q`
([`scripts/arrays_2d.py`](scripts/arrays_2d.py)). Взаимная корреляция разных последовательностей оказалась на уровне
случайной.

Новизна заявлена только в пределах проверенных источников. Само разложение следует из классической теории; новым может
быть лишь явное отождествление сомножителей и элементарное доказательство, проверенное в Lean.
