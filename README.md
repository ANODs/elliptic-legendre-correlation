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
new".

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

The general case, where `f` has roots (`E` has 2-torsion), is also stated precisely:

```
A(T) = −χ(−1) · ( a(E_{∞,t}) + Σ_{f(e)=0} χ(t − e) · a(E_{e,t}) ),     E_{e,t} : w² = (x − t)·f(x)/(x − e).
```

It is checked numerically on 14 859 cases (all primes 11…599, both even and odd group order). In Lean its proof is
still `sorry`, because it needs 2-descent (Kummer characters of `E/2E`), which Mathlib does not have yet.

## Status of the formalization

| Declaration | Statement | Status |
|---|---|---|
| `chord_lemma` | `x(R+S) − x(R−S) = −4·y_R·y_S/(x_R − x_S)²` | proved |
| `chord_sign` | `χ(x(R+S) − x(R−S)) = χ(−1)·χ(y_R)·χ(y_S)` | proved |
| `pointwise` | `ε(U)·ε(U+T) = χ(−1)·χ(x(2U+T) − t)` | proved |
| `sum_double_shift` | without 2-torsion, `U ↦ 2U + T` is a bijection | proved |
| `sum_xi` | `Σ_P χ(x(P) − t) = 1 + Σ_x χ((x − t)·f(x))` | proved |
| **`autocorrelation_odd`** | **the main theorem above** | **proved** |
| `autocorrelation` | general case with 2-torsion | statement only (`sorry`) |

The group law, the points and the curve equation all come from Mathlib (`WeierstrassCurve.Affine.Point`). The file
defines nothing beyond the signs `ε`, `ξ` and the two trace sums.

`#print axioms EllipticLegendre.autocorrelation_odd` gives `[propext, Classical.choice, Quot.sound]`, the standard axioms
of Lean with no `sorryAx`.

## Building

```bash
lake exe cache get
lake build
```

Checked with Lean `v4.36.0` and Mathlib `v4.36.0`.

## Proof sketch

1. **Chord lemma.** Put `R = U + T` and `S = U`. Then `x(R+S) − x(R−S) = x(2U+T) − t = −4·y_R·y_S/(x_R − x_S)²`. Taking
   `χ` of both sides turns the product of two signs into one character value: `ε(U)ε(U+T) = χ(−1)·χ(x(2U+T) − t)`. The
   degenerate points `U ∈ {O, −T}` and `2U + T = O` are checked separately.
2. **Doubling is a bijection.** Without roots of `f` there are no points of order 2, so `U ↦ 2U + T` is injective, and on a
   finite group it is a bijection. Hence `A(T) = χ(−1) · Σ_P χ(x(P) − t)`.
3. **Point count.** Over each `x` lie `1 + χ(f(x))` points, and `Σ_x χ(x − t) = 0`. Hence
   `Σ_P χ(x(P) − t) = 1 + Σ_x χ((x − t)·f(x)) = −a(E_{∞,t})`.

---

## Русская версия

**Задача.** Для эллиптической кривой `y² = f(x)` над конечным полем нечётной характеристики каждой точке сопоставляется
знак `ε(P) = χ(y(P))`, символ Лежандра её ординаты. Вопрос: насколько знак точки `U` связан со знаком `U + T`, то есть
чему равна автокорреляция `A(T) = Σ_U ε(U)·ε(U+T)`. В просмотренной литературе (Мерай, Чен, Чен–Сяо, Лю–Чжань–Ван,
Кохель–Шпарлинский, обзор Винтерхофа) для таких сумм есть только верхние оценки.

**Результат (доказан в Lean полностью).** Если у `f` нет корней (порядок группы нечётный), то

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

**Общий случай** (у `f` есть корни) сформулирован точно и проверен численно на 14 859 тождествах. Его доказательство в
Lean пока `sorry`: нужен 2-спуск, которого нет в Mathlib.

Новизна заявлена только в пределах проверенных источников. Приёмы классические, и формула может быть известна
специалистам.
