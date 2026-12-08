/-
# Спектр знаков χ(y) на эллиптической кривой

Обозначения как в `EllipticLegendre.lean`: `E : y² = f(x)` над конечным полем `F` нечётной
характеристики, `ε(P) = χ(y(P))`, `A(T) = Σ_U ε(U)·ε(U+T)`.

Для аддитивного характера `ψ` группы точек со значениями в коммутативном кольце `R` положим

  `S(ψ) = Σ_P ε(P)·ψ(P)`.

Доказано (без `sorry`):

* `eps_root_add`: сдвиг на точку 2-кручения `(e, 0)` умножает знак на константу,
  `ε((e,0) + P) = χ(−f′(e))·ε(P)`;
* `spec_eq_zero` (правило погасания): если `ψ((e,0)) ≠ χ(−f′(e))`, то `S(ψ) = 0`;
* `spec_sq` (Винер–Хинчин): `S(ψ)² = χ(−1)·Σ_T ψ(T)·A(T)`;
* `power_spectrum_odd`: если у `f` нет корней, то
  `S(ψ)² = χ(−1)·A(O) − Σ_{T ≠ O} ψ(T)·a(E_{∞,x(T)})`,
  то есть спектр мощности есть преобразование Фурье следов Фробениуса кривых `w² = (x − t)·f(x)`.

Оценка `|S(ψ)| ≤ 2√q` (при отсутствии корней) здесь НЕ формализована: она требует гипотезы
Римана для кривых, которой в Mathlib нет. См. раздел «Spectrum» в README.
-/
import EllipticLegendre

open WeierstrassCurve WeierstrassCurve.Affine

namespace EllipticLegendre

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {W : WeierstrassCurve.Affine F}

/-! ## Симметрии знака -/

/-- ε(−P) = χ(−1)·ε(P). -/
lemma eps_neg (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (P : W.Point) :
    eps W (-P) = quadraticChar F (-1) * eps W P := by
  rcases P with _ | ⟨x, y, h⟩
  · show (0 : ℤ) = quadraticChar F (-1) * 0
    rw [mul_zero]
  · rw [Point.neg_some, eps_some, eps_some]
    simp only [negY, ha1, ha3, zero_mul, sub_zero]
    rw [show -y = (-1) * y by ring, map_mul]

variable [W.IsElliptic]

/-- **Сдвиг на точку 2-кручения.** Для корня `e` многочлена `f`:
`ε((e,0) + P) = χ(−f′(e))·ε(P)`. Причина: `y((e,0) + P) = −f′(e)·y(P)/(x(P) − e)²`. -/
lemma eps_root_add (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) {e : F} (he : fcub W e = 0)
    (P : W.Point) :
    eps W (.some e 0 (nonsingular_root ha1 ha3 he) + P) =
      quadraticChar F (-fder W e) * eps W P := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Point.zero_def, add_zero, eps_some, eps_zero, mul_zero]
    simp
  · by_cases hx : x = e
    · have hy : y = 0 := y_eq_zero_of_root ha1 ha3 he (hx ▸ h.1)
      rw [Point.add_of_Y_eq hx.symm (by rw [hy]; simp [negY, ha1, ha3]), eps_zero, eps_some, hy]
      simp
    · rw [Point.add_of_X_ne (Ne.symm hx)]
      have hy := (equation_iff_sq ha1 ha3 x y).mp h.1
      have hl : W.slope e x 0 y * (x - e) = y := by
        rw [slope_of_X_ne (Ne.symm hx)]
        have : e - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
        field_simp
        ring
      have h3 : (W.addX e x (W.slope e x 0 y) - e) * (x - e) * (x - e) = fder W e * (x - e) := by
        simp only [addX, ha1, zero_mul, add_zero]
        unfold fcub at hy he
        unfold fder
        linear_combination (W.slope e x 0 y * (x - e) + y) * hl + hy + he
      have hprod : (W.addX e x (W.slope e x 0 y) - e) * (x - e) = fder W e :=
        mul_right_cancel₀ (sub_ne_zero.mpr hx) h3
      have hY : W.addY e x 0 (W.slope e x 0 y) * (x - e) ^ 2 = -fder W e * y := by
        simp only [addY, negAddY, negY, ha1, ha3, zero_mul, add_zero, sub_zero]
        linear_combination (-(W.slope e x 0 y) * (x - e)) * hprod - fder W e * hl
      have hχ := congrArg (quadraticChar F) hY
      rw [map_mul, map_mul, quadraticChar_sq_one' (sub_ne_zero.mpr hx), mul_one] at hχ
      rw [eps_some, eps_some]
      exact_mod_cast hχ

/-! ## Спектр -/

section Spectrum

variable {R : Type*} [CommRing R]

variable (W) in
/-- Преобразование Фурье знака: `S(ψ) = Σ_P ε(P)·ψ(P)`. -/
noncomputable def spec (ψ : AddChar W.Point R) : R := ∑ P : W.Point, (eps W P : R) * ψ P

/-- **Правило погасания.** Если у `f` есть корень `e` и `ψ((e,0)) ≠ χ(−f′(e))`, то `S(ψ) = 0`:
функция `ε` (анти)инвариантна относительно сдвига на `(e,0)`, а `ψ` имеет другую чётность. -/
theorem spec_eq_zero [IsDomain R] (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) {e : F}
    (he : fcub W e = 0) (ψ : AddChar W.Point R)
    (hψ : ψ (.some e 0 (nonsingular_root ha1 ha3 he)) ≠ ((quadraticChar F (-fder W e) : ℤ) : R)) :
    spec W ψ = 0 := by
  obtain ⟨Te, hTe⟩ : ∃ Te : W.Point, Te = .some e 0 (nonsingular_root ha1 ha3 he) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = quadraticChar F (-fder W e) := ⟨_, rfl⟩
  rw [← hTe, ← hc] at hψ
  have hc2 : c * c = 1 := by
    rw [hc, ← pow_two]
    exact quadraticChar_sq_one (neg_ne_zero.mpr (fder_ne_zero ha1 ha3 he))
  have hcR : (c : R) * (c : R) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → R) hc2
  have hshift : spec W ψ = (c : R) * ψ Te * spec W ψ := by
    unfold spec
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addLeft Te) (fun P => (eps W P : R) * ψ P)]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [Equiv.coe_addLeft]
    rw [hTe, eps_root_add ha1 ha3 he, AddChar.map_add_eq_mul, ← hc]
    push_cast
    ring
  have hne : (1 : R) - (c : R) * ψ Te ≠ 0 := by
    intro h
    apply hψ
    linear_combination (-(c : R)) * h - ψ Te * hcR
  have hzero : ((1 : R) - (c : R) * ψ Te) * spec W ψ = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hzero).resolve_left hne

omit [W.IsElliptic] in
/-- `Σ_U ε(U)·ψ(−U) = χ(−1)·S(ψ)`. -/
lemma spec_neg (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (ψ : AddChar W.Point R) :
    ∑ U : W.Point, (eps W U : R) * ψ (-U) = ((quadraticChar F (-1) : ℤ) : R) * spec W ψ := by
  unfold spec
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.neg W.Point)]
  refine Finset.sum_congr rfl fun U _ => ?_
  simp only [Equiv.neg_apply, neg_neg]
  rw [eps_neg ha1 ha3]
  push_cast
  ring

omit [W.IsElliptic] in
/-- Свёртка: `S(ψ)·Σ_U ε(U)ψ(−U) = Σ_T ψ(T)·A(T)`. -/
lemma spec_mul_spec (ψ : AddChar W.Point R) :
    spec W ψ * (∑ U : W.Point, (eps W U : R) * ψ (-U)) =
      ∑ T : W.Point, ψ T * (autocorr W T : R) := by
  have hL : spec W ψ * (∑ U : W.Point, (eps W U : R) * ψ (-U))
      = ∑ U : W.Point, ∑ V : W.Point, ((eps W V : R) * ψ V) * ((eps W U : R) * ψ (-U)) := by
    unfold spec
    rw [Finset.sum_mul_sum, Finset.sum_comm]
  have hR : ∑ T : W.Point, ψ T * (autocorr W T : R)
      = ∑ U : W.Point, ∑ T : W.Point, ψ T * ((eps W U : R) * (eps W (U + T) : R)) := by
    unfold autocorr
    simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft U)
    (fun V => ((eps W V : R) * ψ V) * ((eps W U : R) * ψ (-U)))]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [Equiv.coe_addLeft]
  have h1 : ψ (U + T) * ψ (-U) = ψ T := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    abel
  linear_combination ((eps W (U + T) : R) * (eps W U : R)) * h1

omit [W.IsElliptic] in
/-- **Винер–Хинчин.** `S(ψ)² = χ(−1)·Σ_T ψ(T)·A(T)`: квадрат преобразования Фурье знака есть
(с точностью до знака `χ(−1)`) преобразование Фурье автокорреляции. -/
theorem spec_sq (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (ψ : AddChar W.Point R) :
    spec W ψ ^ 2 =
      ((quadraticChar F (-1) : ℤ) : R) * ∑ T : W.Point, ψ T * (autocorr W T : R) := by
  have hχ : ((quadraticChar F (-1) : ℤ) : R) * ((quadraticChar F (-1) : ℤ) : R) = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → R) (chi_neg_one_sq (F := F))
  rw [← spec_mul_spec, spec_neg ha1 ha3]
  linear_combination (-(spec W ψ ^ 2)) * hχ

variable (W) in
/-- След `a(E_{∞,x(T)})` как функция точки `T`; в `O` положен нулём. -/
def apInfPt : W.Point → ℤ
  | .zero => 0
  | .some x _ _ => apInf W x

/-- **Спектр мощности, случай нечётного порядка.** Если у `f` нет корней в `F`, то для любого
характера `ψ` группы точек

  `S(ψ)² = χ(−1)·A(O) − Σ_{T ≠ O} ψ(T)·a(E_{∞,x(T)})`,   `E_{∞,t} : w² = (x − t)·f(x)`.

Спектр знаковой последовательности есть преобразование Фурье следов Фробениуса. -/
theorem power_spectrum_odd (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (hF : ringChar F ≠ 2)
    (hnoroot : ∀ x, fcub W x ≠ 0) (ψ : AddChar W.Point R) :
    spec W ψ ^ 2 =
      ((quadraticChar F (-1) : ℤ) : R) * (autocorr W 0 : R)
        - ∑ T : W.Point, ψ T * (apInfPt W T : R) := by
  have hχ : ((quadraticChar F (-1) : ℤ) : R) * ((quadraticChar F (-1) : ℤ) : R) = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → R) (chi_neg_one_sq (F := F))
  have key : ∑ T : W.Point, (ψ T * (autocorr W T : R)
      + ((quadraticChar F (-1) : ℤ) : R) * (ψ T * (apInfPt W T : R))) = (autocorr W 0 : R) := by
    rw [Fintype.sum_eq_single (0 : W.Point)]
    · have h0 : apInfPt W (0 : W.Point) = 0 := rfl
      rw [h0, AddChar.map_zero_eq_one]
      simp
    · intro T hT
      rcases T with _ | ⟨t, y, h⟩
      · exact absurd rfl hT
      · rw [autocorrelation_odd ha1 ha3 hF hnoroot h]
        have hap : apInfPt W (.some t y h) = apInf W t := rfl
        rw [hap]
        push_cast
        ring
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at key
  rw [spec_sq ha1 ha3]
  linear_combination ((quadraticChar F (-1) : ℤ) : R) * key
    - (∑ T : W.Point, ψ T * (apInfPt W T : R)) * hχ

end Spectrum

end EllipticLegendre
