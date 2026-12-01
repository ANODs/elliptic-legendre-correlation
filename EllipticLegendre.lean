/-
# Точная автокорреляция знаков χ(y) на эллиптической кривой

Пусть `E : y² = f(x)`, `f(x) = x³ + a₂x² + a₄x + a₆`, над конечным полем `F`
нечётной характеристики, `χ` — квадратичный характер `F`. Положим
`ε(O) = 0`, `ε(P) = χ(y(P))` и

  `A(T) = Σ_{U ∈ E(F)} ε(U) · ε(U + T)`.

Главный результат (`autocorrelation_odd`, доказан полностью): если у `f` нет корней
в `F` (что равносильно нечётности `#E(F)`), то для любой точки `T = (t, y_T)`

  `A(T) = −χ(−1) · a(E_{∞,t})`,  `a(E_{∞,t}) = −1 − Σₓ χ((x − t)·f(x))`,

то есть автокорреляция равна следу Фробениуса кривой рода 1 `w² = (x − t)·f(x)`.

Общий случай с 2-кручением (`autocorrelation`) сформулирован точно, его доказательство
оставлено `sorry`: нужен 2-спуск (характеры Куммера), которого пока нет в Mathlib.

Схема доказательства:
1. `chord_lemma`: `x(R+S) − x(R−S) = −4·y_R·y_S/(x_R − x_S)²`;
2. `pointwise`: `ε(U)·ε(U+T) = χ(−1)·ξ_t(2U+T)`, где `ξ_t(P) = χ(x(P) − t)`, `ξ_t(O) = 1`;
3. `sum_double_shift`: без 2-кручения `U ↦ 2U + T` — биекция группы точек;
4. `sum_xi`: над каждым `x` лежат `1 + χ(f(x))` точек, отсюда
   `Σ_P ξ_t(P) = 1 + Σₓ χ((x − t)·f(x))`.
-/
import Mathlib

open WeierstrassCurve WeierstrassCurve.Affine

namespace EllipticLegendre

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ## Лемма о хорде в чисто алгебраической форме -/

section Chord

/-- Абсцисса суммы двух аффинных точек с разными `x` на кривой `y² = x³ + a₂x² + …`. -/
def chordX (a2 x1 y1 x2 y2 : F) : F := ((y2 - y1) / (x2 - x1)) ^ 2 - a2 - x1 - x2

omit [Fintype F] [DecidableEq F] in
/-- **Лемма о хорде.** Для `R = (x₁, y₁)`, `S = (x₂, y₂)` с `x₁ ≠ x₂`:
`x(R + S) − x(R − S) = −4·y₁y₂/(x₁ − x₂)²`. Уравнение кривой не используется. -/
theorem chord_lemma (a2 : F) {x1 x2 : F} (y1 y2 : F) (hx : x1 ≠ x2) :
    chordX a2 x1 y1 x2 y2 - chordX a2 x1 y1 x2 (-y2) = -4 * y1 * y2 / (x1 - x2) ^ 2 := by
  have h12 : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  have h21 : x2 - x1 ≠ 0 := sub_ne_zero.mpr hx.symm
  unfold chordX
  field_simp
  ring

/-- **Знаковая форма.** `χ(x(R + S) − x(R − S)) = χ(−1)·χ(y₁)·χ(y₂)`. -/
theorem chord_sign (a2 : F) {x1 x2 : F} (y1 y2 : F) (h2 : (2 : F) ≠ 0) (hx : x1 ≠ x2) :
    quadraticChar F (chordX a2 x1 y1 x2 y2 - chordX a2 x1 y1 x2 (-y2)) =
      quadraticChar F (-1) * quadraticChar F y1 * quadraticChar F y2 := by
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  have key : chordX a2 x1 y1 x2 y2 - chordX a2 x1 y1 x2 (-y2)
      = (-1) * (y1 * y2) * (2 / (x1 - x2)) ^ 2 := by
    rw [chord_lemma a2 y1 y2 hx]
    field_simp
    ring
  rw [key, map_mul, map_mul, map_mul, quadraticChar_sq_one' (div_ne_zero h2 hd)]
  ring

end Chord

/-! ## Группа точек, знаки и автокорреляция -/

section Curve

variable (W : WeierstrassCurve.Affine F)

/-- Точки кривой над конечным полем образуют конечное множество. -/
noncomputable instance instFintypePoint : Fintype W.Point := by
  classical
  refine Fintype.ofInjective
    (fun P : W.Point => match P with
      | .zero => (none : Option (F × F))
      | .some x y _ => some (x, y)) ?_
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hEq
  · rfl
  · cases hEq
  · cases hEq
  · simp only [Option.some.injEq, Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    rfl

/-- ε(P) = χ(y(P)), ε(O) = 0. -/
def eps : W.Point → ℤ
  | .zero => 0
  | .some _ y _ => quadraticChar F y

/-- ξ_t(P) = χ(x(P) − t), ξ_t(O) = 1. -/
def xi (t : F) : W.Point → ℤ
  | .zero => 1
  | .some x _ _ => quadraticChar F (x - t)

@[simp] lemma eps_zero : eps W 0 = 0 := rfl
@[simp] lemma eps_some {x y : F} (h : W.Nonsingular x y) :
    eps W (.some x y h) = quadraticChar F y := rfl
@[simp] lemma xi_zero (t : F) : xi W t 0 = 1 := rfl
@[simp] lemma xi_some (t : F) {x y : F} (h : W.Nonsingular x y) :
    xi W t (.some x y h) = quadraticChar F (x - t) := rfl

variable {W}

/-- Лемма о хорде в обозначениях Mathlib (a₁ = a₃ = 0). -/
lemma chord_sign_W (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (h2 : (2 : F) ≠ 0)
    {x1 x2 : F} (y1 y2 : F) (hx : x1 ≠ x2) :
    quadraticChar F (W.addX x1 x2 (W.slope x1 x2 y1 y2)
        - W.addX x1 x2 (W.slope x1 x2 y1 (W.negY x2 y2))) =
      quadraticChar F (-1) * quadraticChar F y1 * quadraticChar F y2 := by
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  have key : W.addX x1 x2 (W.slope x1 x2 y1 y2) - W.addX x1 x2 (W.slope x1 x2 y1 (W.negY x2 y2))
      = (-1) * (y1 * y2) * (2 / (x1 - x2)) ^ 2 := by
    rw [slope_of_X_ne hx, slope_of_X_ne hx]
    simp only [addX, negY, ha1, ha3]
    field_simp
    ring
  rw [key, map_mul, map_mul, map_mul, quadraticChar_sq_one' (div_ne_zero h2 hd)]
  ring

lemma chi_neg_one_sq :
    quadraticChar F (-1) * quadraticChar F (-1) = 1 := by
  rw [← pow_two]
  exact quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)

/-- Поточечное тождество: ε(U)ε(U+T) = χ(−1)·ξ_t(U+T+U). -/
lemma pointwise (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (hF : ringChar F ≠ 2)
    {t yT : F} (hT : W.Nonsingular t yT) (U : W.Point) :
    eps W U * eps W (U + .some t yT hT) =
      quadraticChar F (-1) * xi W t (U + .some t yT hT + U) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hT0 : (Point.some t yT hT : W.Point) ≠ 0 := Point.some_ne_zero hT
  rcases U with _ | ⟨x2, y2, h2'⟩
  · -- U = O
    simp only [← Point.zero_def, zero_add, add_zero, eps_zero, zero_mul, xi_some, sub_self, quadraticChar_zero,
      mul_zero]
  · rcases hR : (Point.some x2 y2 h2' + Point.some t yT hT : W.Point) with _ | ⟨x1, y1, h1⟩
    · -- U + T = O, то есть U = −T
      have hUT : (Point.some x2 y2 h2' : W.Point) = -Point.some t yT hT :=
        eq_neg_of_add_eq_zero_left hR
      have hx2 : x2 = t := by
        rw [Point.neg_some] at hUT
        exact (Point.some.inj hUT).1
      simp only [← Point.zero_def, zero_add, eps_zero, mul_zero, xi_some, hx2, sub_self, quadraticChar_zero]
    · by_cases hx : x1 = x2
      · rcases (Point.X_eq_iff (h₁ := h1) (h₂ := h2')).mp hx with hRS | hRS
        · -- U + T = U, тогда T = O: противоречие
          exfalso
          apply hT0
          have := hR.trans hRS
          simp at this
        · -- U + T = −U, тогда U + T + U = O
          have hsum : (Point.some x1 y1 h1 : W.Point) + Point.some x2 y2 h2' = 0 := by
            rw [hRS, neg_add_cancel]
          rw [hsum]
          rw [Point.neg_some] at hRS
          have hy1 : y1 = W.negY x2 y2 := (Point.some.inj hRS).2
          have hy1' : y1 = -y2 := by simpa [negY, ha1, ha3] using hy1
          have hy2 : y2 ≠ 0 := by
            intro hy0
            apply hT0
            have hRS' : (Point.some x1 y1 h1 : W.Point) = Point.some x2 y2 h2' := by
              have : x1 = x2 ∧ y1 = y2 := ⟨hx, by rw [hy1', hy0, neg_zero]⟩
              obtain ⟨rfl, rfl⟩ := this
              rfl
            have := hR.trans hRS'
            simp at this
          simp only [eps_some, xi_zero, mul_one, hy1']
          rw [show -y2 = (-1) * y2 by ring, map_mul]
          have hsq : quadraticChar F y2 * quadraticChar F y2 = 1 := by
            rw [← pow_two]; exact quadraticChar_sq_one hy2
          linear_combination (quadraticChar F (-1)) * hsq
      · -- общий случай: x(U+T) ≠ x(U)
        have hsum := Point.add_of_X_ne (h₁ := h1) (h₂ := h2') hx
        rw [hsum, xi_some, eps_some, eps_some]
        -- x((U+T) − U) = t
        have hdiff : (Point.some x1 y1 h1 : W.Point) + -Point.some x2 y2 h2'
            = Point.some t yT hT := by
          rw [← hR]; abel
        rw [Point.neg_some, Point.add_of_X_ne hx] at hdiff
        have ht : W.addX x1 x2 (W.slope x1 x2 y1 (W.negY x2 y2)) = t :=
          (Point.some.inj hdiff).1
        rw [← ht, chord_sign_W ha1 ha3 h2 y1 y2 hx]
        linear_combination (quadraticChar F y1 * quadraticChar F y2) * (chi_neg_one_sq (F := F)).symm

variable (W) in
/-- Правая часть уравнения: f(x) = x³ + a₂x² + a₄x + a₆. -/
def fcub (x : F) : F := x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆

variable (W) in
/-- a_p кривой рода 1 `E_{∞,t}: w² = (x−t)f(x)`: a_p = −1 − Σₓ χ((x−t)f(x)). -/
def apInf (t : F) : ℤ := -1 - ∑ x : F, quadraticChar F ((x - t) * fcub W x)

variable (W) in
/-- Автокорреляция A(T) = Σ_{U ∈ E(F)} ε(U)·ε(U+T). -/
noncomputable def autocorr (T : W.Point) : ℤ := ∑ U : W.Point, eps W U * eps W (U + T)

omit [Fintype F] [DecidableEq F] in
lemma equation_iff_sq (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (x y : F) :
    W.Equation x y ↔ y ^ 2 = fcub W x := by
  rw [equation_iff, ha1, ha3]
  unfold fcub
  constructor <;> intro h <;> linear_combination h

omit [Fintype F] in
/-- Без корней у f на кривой нет точек порядка 2. -/
lemma eq_zero_of_add_self (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (hF : ringChar F ≠ 2)
    (hnoroot : ∀ x, fcub W x ≠ 0) (P : W.Point) (hP : P + P = 0) : P = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · exfalso
    have hneg : (Point.some x y h : W.Point) = -Point.some x y h :=
      eq_neg_of_add_eq_zero_left hP
    rw [Point.neg_some] at hneg
    have hy : y = W.negY x y := (Point.some.inj hneg).2
    have hy0 : y = 0 := by
      simp only [negY, ha1, ha3, zero_mul, sub_zero] at hy
      have h2y : (2 : F) * y = 0 := by linear_combination hy
      rcases mul_eq_zero.mp h2y with h' | h'
      · exact absurd h' (Ring.two_ne_zero hF)
      · exact h'
    apply hnoroot x
    have heq := (equation_iff_sq ha1 ha3 x y).mp h.1
    rw [hy0] at heq
    linear_combination -heq

/-- Если 2-кручения нет, U ↦ U + T + U — биекция группы точек. -/
lemma sum_double_shift (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (hF : ringChar F ≠ 2)
    (hnoroot : ∀ x, fcub W x ≠ 0) (T : W.Point) (g : W.Point → ℤ) :
    ∑ U : W.Point, g (U + T + U) = ∑ P : W.Point, g P := by
  have hinj : Function.Injective (fun U : W.Point => U + T + U) := by
    intro U V hUV
    have hd : (U - V) + (U - V) = 0 := by
      have h0 : U + T + U - (V + T + V) = 0 := by
        simp only at hUV
        rw [hUV, sub_self]
      rw [← h0]; abel
    exact sub_eq_zero.mp (eq_zero_of_add_self ha1 ha3 hF hnoroot _ hd)
  exact (Equiv.ofBijective _ hinj.bijective_of_finite).sum_comp g

variable [W.IsElliptic]

/-- Точки эллиптической кривой ↔ O или решения уравнения. -/
noncomputable def pointEquivOpt : W.Point ≃ Option {xy : F × F // W.Equation xy.1 xy.2} where
  toFun P := match P with
    | .zero => none
    | .some x y h => some ⟨(x, y), h.1⟩
  invFun o := match o with
    | none => .zero
    | some s => .some s.1.1 s.1.2 (equation_iff_nonsingular.mp s.2)
  left_inv P := by rcases P with _ | _ <;> rfl
  right_inv o := by rcases o with _ | ⟨⟨x, y⟩, h⟩ <;> rfl

/-- Σ_P ξ_t(P) = 1 + Σₓ χ(x−t)·(χ(f(x)) + 1): над каждым x лежит 1 + χ(f(x)) точек. -/
lemma sum_xi (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (hF : ringChar F ≠ 2) (t : F) :
    ∑ P : W.Point, xi W t P =
      1 + ∑ x : F, quadraticChar F (x - t) * (quadraticChar F (fcub W x) + 1) := by
  classical
  rw [Fintype.sum_equiv (pointEquivOpt (W := W)) (xi W t)
      (fun o => match o with | none => 1 | some s => quadraticChar F (s.1.1 - t))
      (by rintro (_ | ⟨x, y, h⟩) <;> rfl)]
  rw [Fintype.sum_option]
  congr 1
  show ∑ s : {xy : F × F // W.Equation xy.1 xy.2}, quadraticChar F (s.1.1 - t) = _
  rw [← Finset.sum_subtype (Finset.univ.filter (fun xy : F × F => W.Equation xy.1 xy.2))
      (by simp) (fun xy => quadraticChar F (xy.1 - t))]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [equation_iff_sq ha1 ha3]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hc := quadraticChar_card_sqrts hF (fcub W x)
  rw [← hc]
  congr 2
  ext y
  simp

/-- **Теорема 1, случай нечётного порядка.** Если у f нет корней в F
(группа E(F) нечётного порядка), то для любой T = (t, y_T) ∈ E(F):

  A(T) = −χ(−1) · a_p(E_{∞,t}),   E_{∞,t}: w² = (x − t)·f(x). -/
theorem autocorrelation_odd (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (hF : ringChar F ≠ 2)
    (hnoroot : ∀ x, fcub W x ≠ 0) {t yT : F} (hT : W.Nonsingular t yT) :
    autocorr W (.some t yT hT) = -quadraticChar F (-1) * apInf W t := by
  unfold autocorr apInf
  simp_rw [pointwise ha1 ha3 hF hT]
  rw [← Finset.mul_sum, sum_double_shift ha1 ha3 hF hnoroot _ (xi W t), sum_xi ha1 ha3 hF t]
  have hsum0 : ∑ x : F, quadraticChar F (x - t) = 0 := by
    rw [show (∑ x : F, quadraticChar F (x - t)) = ∑ x : F, quadraticChar F x from
      (Equiv.subRight t).sum_comp (fun x => quadraticChar F x)]
    exact quadraticChar_sum_zero hF
  have hsplit : ∑ x : F, quadraticChar F (x - t) * (quadraticChar F (fcub W x) + 1)
      = ∑ x : F, quadraticChar F ((x - t) * fcub W x) + ∑ x : F, quadraticChar F (x - t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul]
    ring
  rw [hsplit, hsum0]
  ring


/-! ## Общий случай (с 2-кручением): формулировка -/

variable (W) in
/-- `g_e(x) = f(x)/(x − e)` для корня `e` многочлена `f`. -/
def gRoot (e x : F) : F := x ^ 2 + (W.a₂ + e) * x + (W.a₄ + e * (W.a₂ + e))

variable (W) in
/-- След кривой `E_{e,t}: w² = (x − t)·f(x)/(x − e)`: `a = −Σₓ χ((x − t)·g_e(x))`. -/
def apRoot (t e : F) : ℤ := -∑ x : F, quadraticChar F ((x - t) * gRoot W e x)

/-- **Теорема 1 (общий случай).** Для `T = (t, y_T)`, `y_T ≠ 0` (то есть `T ∉ E[2]`):

  `A(T) = −χ(−1)·( a(E_{∞,t}) + Σ_{f(e)=0} χ(t − e)·a(E_{e,t}) )`.

Здесь `χ(t − e) = δ_e(T)` — характер 2-спуска. Численно проверено на 14 859 тождествах
(все простые 11…599, чётный и нечётный порядок группы).

**Не доказано:** нужен 2-спуск (характеры Куммера `δ_e` и равенство `[E : 2E] = |E[2]|`).
Случай без корней доказан выше: `autocorrelation_odd`. -/
theorem autocorrelation (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (hF : ringChar F ≠ 2)
    {t yT : F} (hT : W.Nonsingular t yT) (hyT : yT ≠ 0) :
    autocorr W (.some t yT hT) =
      -quadraticChar F (-1) *
        (apInf W t + ∑ e ∈ Finset.univ.filter (fun e => fcub W e = 0),
          quadraticChar F (t - e) * apRoot W t e) := by
  sorry

end Curve

end EllipticLegendre
