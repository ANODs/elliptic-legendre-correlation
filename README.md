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
