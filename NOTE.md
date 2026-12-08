# Autocorrelation of power residue symbols of division polynomials on elliptic curves

*A short note. December 2026. Repository: <https://github.com/ANODs/elliptic-legendre-correlation>.*

*How this was produced: the statements were found by computer experiments and written with an AI assistant
(Claude). The case `n = 2` is formalized in Lean 4 with Mathlib. The general case is proved below over `ℂ`; the
passage to finite fields is sketched; everything is checked numerically. We have not found the identity of
Theorem 1 in the literature and would be grateful to learn whether it is known.*

## 1. Statement

Let `E : y² = x³ + a₂x² + a₄x + a₆` be an elliptic curve, `ψ_n` its `n`-th division polynomial
(`ψ₁ = 1`, `ψ₂ = 2y`), viewed as a function on `E` with divisor `[n]^*(O) − n²·(O)`.

For a point `T ≠ O` and `n ≥ 2` let `G_T` be the function on `E` with divisor

```
div G_T = ((n−1)T) + (n−1)·(−T) − n·(O),
```

normalised so that the monomial of highest pole order in its expansion in `xᵃ`, `xᵃy` has coefficient 1. It is
`x − x(T)` for `n = 2` and the tangent line at `−T` for `n = 3`. In general it is the product of the lines through
`−mT` and `−T`, `m = 1, …, n−2`, divided by the vertical lines through `−mT`, `m = 2, …, n−2` (Miller's function
`f_{n−2,−T}` times one more line).

**Theorem 1 (pointwise identity).** For `U, T` in general position,

```
ψ_n(U) / ψ_n(U + T) = −ψ_{n−1}(T) · G_T(nU + (n−1)T) · h_T(U)ⁿ,
```

where `h_T` is a rational function on `E`, defined over the field of definition of `E` and `T`, with leading
coefficient `−ψ_{n−1}(T)/ψ_n(T)` at `O`.

Now let `E` be defined over `F_q`, `q` odd, `q ≡ 1 (mod n)`, and let `χ` be a character of `F_q^×` of order `n`. Put

```
s(P) = χ(ψ_n(P))   (0 at O and on E[n]),        A_n(T) = Σ_{U ∈ E(F_q)} s(U) · conj(s(U + T)).
```

**Theorem 2 (autocorrelation).** Suppose `E(F_q)` has no point of order dividing `n` other than `O`, and
`(n−1)T ≠ O`. Then

```
A_n(T) = χ(−ψ_{n−1}(T)) · Σ_{V ∈ E(F_q)} χ(G_T(V)),        χ(G_T(O)) := 1.
```

**Corollaries.**

1. `|A_n(T)| ≤ 2√q` for every `n`. The function `G_T` has two zeros, of orders prime to `n`, and a pole of order
   `n`, so the general estimate for `Σ_P χ(f(P))` on a curve (for instance Beelen–Doumen, Proposition 3) gives
   `(2g − 2 + 2)·√q = 2√q`. Applied to `ψ_n(U)/ψ_n(U+T)` directly, the same estimate gives `2n²·√q`.
2. `A_n(T)` is real and lies in `ℤ[ζ_n + ζ_n⁻¹]`. Indeed `ψ_n(−P) = ±ψ_n(P)` gives `A_n(−T) = A_n(T)`, while
   `A_n(−T) = conj(A_n(T))` by definition. So `A_n(T)` is a rational integer for `n = 2, 3, 4, 6`, an element of
   `ℤ[(1+√5)/2]` for `n = 5`, and so on.
3. For `n = 2` this is the formula `A(T) = χ(−1)·(1 + Σ_x χ((x − t)·f(x)))`, the Frobenius trace of
   `w² = (x − t)·f(x)` up to sign. For `n = 3`, `A₃(T) = −a(E′_T)` for an explicit plane cubic `E′_T`.

## 2. Proof of Theorem 1 over ℂ

Write `x = ℘(z) − a₂/3`, `y = ℘′(z)/2`, and let `u, t` be the arguments of `U, T`. Recall

```
ψ_n(z) = (−1)^{n+1} · σ(nz) / σ(z)^{n²}.
```

The function `σ(v − (n−1)t)·σ(v + t)^{n−1}/σ(v)ⁿ` is elliptic in `v` with the divisor of `G_T`. Near `v = 0` we have
`x ~ v⁻²`, `y ~ −v⁻³`, so the normalisation of `G_T` means `G_T ~ (−1)ⁿ·v⁻ⁿ`, and therefore

```
G_T(v) = (−1)^{n+1} · σ(v − (n−1)t) · σ(v + t)^{n−1} / ( σ(v)ⁿ · σ((n−1)t) · σ(t)^{n−1} ).
```

Substitute `v = nu + (n−1)t`. Then `v − (n−1)t = nu` and `v + t = n(u + t)`, so

```
G_T(nu + (n−1)t) = (−1)^{n+1} · σ(nu) · σ(n(u+t))^{n−1} / ( σ(nu + (n−1)t)ⁿ · σ((n−1)t) · σ(t)^{n−1} ).
```

Dividing `ψ_n(u)/ψ_n(u+t) = σ(nu)·σ(u+t)^{n²} / (σ(u)^{n²}·σ(n(u+t)))` by this expression, the factor `σ(nu)`
cancels and the rest is

```
(−1)^{n+1} · σ((n−1)t) · σ(t)^{n−1} · [ σ(u+t)ⁿ · σ(nu + (n−1)t) / ( σ(u)ⁿ · σ(n(u+t)) ) ]ⁿ.
```

Since `σ((n−1)t) = (−1)ⁿ·ψ_{n−1}(t)·σ(t)^{(n−1)²}`, the constant in front equals `−ψ_{n−1}(t)·σ(t)^{n(n−1)}`. Hence
the identity holds with

```
h_T(u) = σ(t)^{n−1} · σ(u+t)ⁿ · σ(nu + (n−1)t) / ( σ(u)ⁿ · σ(n(u+t)) ).
```

The quasi-periods cancel, so `h_T` is elliptic in `u` (and in `t`). Its divisor is defined over the field of `E`
and `T`, and its leading coefficient at `u = 0` is `σ(t)^{2n−1}·σ((n−1)t)/σ(nt) = −ψ_{n−1}(T)/ψ_n(T)`, so `h_T` is
defined over that field. In the language of elliptic nets, `h_T(U) = ±W(n, n−1)/ψ_n(U + T)` for the net attached to
`(U, T)`. ∎

**Finite fields (sketch).** Over any field the two sides of Theorem 1 have the same divisor modulo `n`-th powers
of functions, so they differ by a constant, well defined modulo `n`-th powers. To see that the constant is
trivial, lift `E` and `T` to a discrete valuation ring of characteristic 0 and reduce the identity; the reduction
of `h_T` is a nonzero function because all other terms reduce to nonzero functions when `ψ_{n−1}(T) ≠ 0`. We have
not written out the details.

## 3. Proof of Theorem 2

By Theorem 1, `s(U)·conj(s(U+T)) = χ(−ψ_{n−1}(T))·χ(G_T(nU + (n−1)T))` whenever both sides are nonzero. Without
`n`-torsion the map `U ↦ V = nU + (n−1)T` is a bijection of `E(F_q)`. The points `U = O` and `U = −T`, where the
left side is 0, go to the zeros `(n−1)T` and `−T` of `G_T`. The remaining exceptional point is the one with
`V = O`: there `G_T` has a pole of order `n` with leading coefficient `(−1)ⁿ`, `h_T` has a simple zero, and the
product `G_T·h_Tⁿ` is `(−1)ⁿ` times an `n`-th power, so the term equals `χ(−ψ_{n−1}(T))`. This is the convention
`χ(G_T(O)) = 1`. ∎

## 4. An explicit quotient curve

Put `c = −ψ_{n−1}(T)`, `B = −(n−2)T`, `σ(V) = (n−2)T − V`. The points `V`, `σ(V)`, `B` are collinear; let `u` be
the slope of that line and `u₁` the slope of the line through `B` and `−T`. The same sigma computation gives

```
G_T(V) · G_T(σV) = κ · (u − u₁)ⁿ,      κ = ψ_{n−1}(T)^{n−2} / ψ_{n−2}(T)ⁿ,
```

and `τ(u) = G_T(V) + G_T(σV)` is a monic polynomial of degree `n` in `u`. So with `λ = ψ_{n−1}(T)/ψ_{n−2}(T)` the
map `(V, w) ↦ (σV, λ(u − u₁)/w)` is an involution of the curve `wⁿ = c·G_T(V)`, which together with `w ↦ ζ_n·w`
generates a dihedral group. With the Dickson polynomial `D_n(w + m/w, m) = wⁿ + (m/w)ⁿ` the quotient is

```
D_n(v, λ·(u − u₁)) = c · τ(u),        v = w + λ(u − u₁)/w.
```

For `n = 3` this is `E′_T : v³ − 3M(u)v = M(u)(u² − a₂ − 3t)` with `M(u) = 2y_T·u + f′(t)`. For odd `n`, counting
points fibre by fibre shows that the number of affine points is `q + Σ_{j=1}^{(n−1)/2} A_n^{(j)}(T) + O(1)`, where
`A_n^{(j)}` is the autocorrelation for `χ^j`. That the quotient of a curve with such a dihedral action has real
multiplication by `ℤ[ζ_n + ζ_n⁻¹]`, and that Dickson polynomials describe it, is known (Ellenberg; Tautz, Top and
Verberkmoes; Kohel and Smith). The case here is a cyclic cover of an elliptic curve branched at two points.

## 5. Evidence

- **Lean.** For `n = 2` the formula of Theorem 2, and its extension to curves with 2-torsion, are proved in
  Lean 4 with Mathlib (`EllipticLegendre.lean`, no `sorry`), together with Hasse's bound, which gives
  `A₂(T)² ≤ 4q` when the cubic has no roots (`EllipticManin.lean`).
- **Numerics** (`scripts/leveln_check.py`, levels 2 to 8, `p < 400`): the pointwise identity with the constant
  `−ψ_{n−1}(T)`, the sum formula, reality and the bound `2√p` for all Galois conjugates on 100 shifts per level; the
  rank-2 relation between the sums over `F_p` and `F_{p²}`; the norm identity with the constant `κ`; a control with
  a wrong shift, which fails. On secp256k1 the pointwise identity holds on 200 random pairs for each of
  `n = 2, 3, 6`.

## 6. What we do not know

1. Is Theorem 1 known? It looks like a statement about elliptic nets, and it extends to non-torsion `T` the way
   the Tate pairing is computed from division polynomials.
2. With rational `n`-torsion the pointwise identity still holds; numerically `|A_n(T)| ≤ 2·#E[n](F_q)·√q` for
   `T ∉ E[n]`. We have no complete statement.
3. The exact number of points of the Dickson model (the curve is singular for `n ≥ 5`), and the model for even `n`.
4. The spectrum `Σ_P s(P)·ψ(P)` over characters `ψ` of `E(F_q)`: for `n = 2` it is governed by the quaternion
   group, for `n = 3` by the Heisenberg group of order 27; the bounds we expect are not proved.

## References

- P. Beelen, J. Doumen, *Pseudorandom sequences from elliptic curves*.
- S. Bhakta, I. E. Shparlinski, *On the correlations between character sums of division polynomials under shifts*,
  arXiv:2507.09271.
- J. Ellenberg, *Endomorphism algebras of Jacobians*, Adv. Math. 162 (2001).
- D. Kohel, B. Smith, *Efficiently computable endomorphisms for hyperelliptic curves*, ANTS-VII (2006).
- I. E. Shparlinski, K. E. Stange, *Character sums with division polynomials*, Canad. Math. Bull. 55 (2012).
- K. E. Stange, *The Tate pairing via elliptic nets*, Pairing 2007.
- W. Tautz, J. Top, A. Verberkmoes, *Explicit hyperelliptic curves with real multiplication and permutation
  polynomials*, Canad. J. Math. 43 (1991).
