/-
# Теорема Хассе: элементарное доказательство Манина

Цель файла — доказать `HasseBound F` из `EllipticHasse.lean` для любого конечного поля `F`,
то есть `(Σₓ χ(f(x)))² ≤ 4q` для любой эллиптической кривой `y² = f(x)`.

План (Манин, 1956): над `K = F(t)` рассмотреть подкрутку `f(t)·y² = f(x)`, точки `P₀ = (t, 1)` и
`Q = (t^q, f(t)^{(q−1)/2})`, и степени `d(n)` абсцисс точек `Q + n·P₀` как рациональных функций
от `t`. Тогда `d(n−1) + d(n+1) = 2d(n) + 2`, `d(0) = q`, `d(1) = q + 1 − Σₓ χ(f(x))`, откуда
`d(n) = n² − (Σχ)·n + q ≥ 0` при всех целых `n`.
-/
import EllipticHasse

open Polynomial

namespace EllipticLegendre

namespace Manin

/-! ## Степень рациональной функции и лемма Гаусса для пары -/

section Height

variable {F : Type*} [Field F]

local notation "ι" => algebraMap F[X] (RatFunc F)

/-- Степень рациональной функции: `max(deg числителя, deg знаменателя)` в несократимой записи. -/
noncomputable def ht (x : RatFunc F) : ℕ := max x.num.natDegree x.denom.natDegree

lemma natDegree_eq_of_dvd_dvd {p q : F[X]} (h₁ : p ∣ q) (h₂ : q ∣ p) :
    p.natDegree = q.natDegree :=
  natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (associated_of_dvd_dvd h₁ h₂))

lemma natDegree_eq_of_mul_eq {p q r s : F[X]} (hr : r ≠ 0) (hs : s ≠ 0)
    (hdeg : r.natDegree = s.natDegree) (h : p * r = q * s) : p.natDegree = q.natDegree := by
  by_cases hq : q = 0
  · have hp : p = 0 := by
      rw [hq, zero_mul] at h
      exact (mul_eq_zero.mp h).resolve_right hr
    rw [hp, hq]
  · have hp : p ≠ 0 := by
      rintro rfl
      rw [zero_mul] at h
      exact (mul_ne_zero hq hs) h.symm
    have h' := congrArg natDegree h
    rw [natDegree_mul hp hr, natDegree_mul hq hs] at h'
    omega

/-- Степень дроби `A/B` с взаимно простыми `A`, `B`. -/
lemma ht_div {A B : F[X]} (hcop : IsCoprime A B) (hB : B ≠ 0) :
    ht (ι A / ι B) = max A.natDegree B.natDegree := by
  have hinj := RatFunc.algebraMap_injective F
  have hιB : ι B ≠ 0 := (map_ne_zero_iff _ hinj).mpr hB
  have hden : ι (ι A / ι B).denom ≠ 0 := (map_ne_zero_iff _ hinj).mpr (RatFunc.denom_ne_zero _)
  have h := RatFunc.num_div_denom (ι A / ι B)
  rw [div_eq_div_iff hden hιB] at h
  have hcross : (ι A / ι B).num * B = A * (ι A / ι B).denom := by
    apply hinj
    rw [map_mul, map_mul]
    exact h
  have hc := RatFunc.isCoprime_num_denom (ι A / ι B)
  have n1 : A ∣ (ι A / ι B).num := hcop.dvd_of_dvd_mul_right ⟨_, hcross⟩
  have n2 : (ι A / ι B).num ∣ A := hc.dvd_of_dvd_mul_right ⟨B, hcross.symm⟩
  have d1 : B ∣ (ι A / ι B).denom :=
    hcop.symm.dvd_of_dvd_mul_left ⟨(ι A / ι B).num, by rw [← hcross]; ring⟩
  have d2 : (ι A / ι B).denom ∣ B :=
    hc.symm.dvd_of_dvd_mul_left ⟨A, by rw [hcross]; ring⟩
  unfold ht
  rw [natDegree_eq_of_dvd_dvd n2 n1, natDegree_eq_of_dvd_dvd d2 d1]

lemma coeff_max_ne_zero {A B : F[X]} (hB : B ≠ 0) :
    A.coeff (max A.natDegree B.natDegree) ≠ 0 ∨ B.coeff (max A.natDegree B.natDegree) ≠ 0 := by
  rcases le_total A.natDegree B.natDegree with h | h
  · right
    rw [max_eq_right h]
    exact leadingCoeff_ne_zero.mpr hB
  · rw [max_eq_left h]
    by_cases hA : A = 0
    · right
      rw [hA, natDegree_zero] at h ⊢
      have hb0 : B.natDegree = 0 := Nat.le_zero.mp h
      have hlc : B.coeff B.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hB
      rwa [hb0] at hlc
    · left
      exact leadingCoeff_ne_zero.mpr hA

/-- Лемма Гаусса в бесконечной точке: степени перемножаются без сокращений. -/
lemma max_natDegree_pair {A₁ B₁ A₂ B₂ : F[X]} {m₁ m₂ : ℕ}
    (a1 : A₁.natDegree ≤ m₁) (b1 : B₁.natDegree ≤ m₁) (a2 : A₂.natDegree ≤ m₂)
    (b2 : B₂.natDegree ≤ m₂) (c1 : A₁.coeff m₁ ≠ 0 ∨ B₁.coeff m₁ ≠ 0)
    (c2 : A₂.coeff m₂ ≠ 0 ∨ B₂.coeff m₂ ≠ 0) :
    max (B₁ * B₂).natDegree (max (A₁ * B₂ + A₂ * B₁).natDegree (A₁ * A₂).natDegree)
      = m₁ + m₂ := by
  apply le_antisymm
  · refine max_le ?_ (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (add_le_add b1 b2)
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact natDegree_mul_le.trans (add_le_add a1 b2)
      · exact natDegree_mul_le.trans (by rw [add_comm m₁ m₂]; exact add_le_add a2 b1)
    · exact natDegree_mul_le.trans (add_le_add a1 a2)
  · have cR : (B₁ * B₂).coeff (m₁ + m₂) = B₁.coeff m₁ * B₂.coeff m₂ :=
      coeff_mul_add_eq_of_natDegree_le b1 b2
    have cP : (A₁ * A₂).coeff (m₁ + m₂) = A₁.coeff m₁ * A₂.coeff m₂ :=
      coeff_mul_add_eq_of_natDegree_le a1 a2
    have cS : (A₁ * B₂ + A₂ * B₁).coeff (m₁ + m₂)
        = A₁.coeff m₁ * B₂.coeff m₂ + A₂.coeff m₂ * B₁.coeff m₁ := by
      rw [coeff_add, coeff_mul_add_eq_of_natDegree_le a1 b2, add_comm m₁ m₂,
        coeff_mul_add_eq_of_natDegree_le a2 b1]
    by_contra hlt
    rw [not_le] at hlt
    have r0 : (B₁ * B₂).coeff (m₁ + m₂) = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_left _ _) hlt)
    have s0 : (A₁ * B₂ + A₂ * B₁).coeff (m₁ + m₂) = 0 :=
      coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hlt)
    have p0 : (A₁ * A₂).coeff (m₁ + m₂) = 0 :=
      coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hlt)
    rw [cR] at r0
    rw [cS] at s0
    rw [cP] at p0
    rcases c1 with ha | hb
    · have ha2 : A₂.coeff m₂ = 0 := (mul_eq_zero.mp p0).resolve_left ha
      have hb2 : B₂.coeff m₂ ≠ 0 := c2.resolve_left (not_not.mpr ha2)
      rw [ha2, zero_mul, add_zero] at s0
      exact (mul_ne_zero ha hb2) s0
    · have hb2 : B₂.coeff m₂ = 0 := (mul_eq_zero.mp r0).resolve_left hb
      have ha2 : A₂.coeff m₂ ≠ 0 := c2.resolve_right (not_not.mpr hb2)
      rw [hb2, mul_zero, zero_add] at s0
      exact (mul_ne_zero ha2 hb) s0

/-- Лемма Гаусса в конечных точках: тройка `(B₁B₂, A₁B₂ + A₂B₁, A₁A₂)` примитивна. -/
lemma prim_pair {A₁ B₁ A₂ B₂ : F[X]} (h₁ : IsCoprime A₁ B₁) (h₂ : IsCoprime A₂ B₂) :
    ∃ a b c : F[X], a * (B₁ * B₂) + b * (A₁ * B₂ + A₂ * B₁) + c * (A₁ * A₂) = 1 := by
  obtain ⟨x₁, y₁, e₁⟩ := h₁
  obtain ⟨x₂, y₂, e₂⟩ := h₂
  refine ⟨y₁ * y₂ * (1 + (x₁ * y₂ * (A₁ * B₂) + y₁ * x₂ * (A₂ * B₁)))
      + A₁ * A₂ * (2 * x₁ * x₂ * y₁ * y₂ - (x₁ * y₂) ^ 2 - (y₁ * x₂) ^ 2),
    (x₁ * y₂) ^ 2 * (A₁ * B₂) + (y₁ * x₂) ^ 2 * (A₂ * B₁),
    x₁ * x₂ * (1 + (x₁ * y₂ * (A₁ * B₂) + y₁ * x₂ * (A₂ * B₁))), ?_⟩
  linear_combination (1 + (x₁ * y₂ * (A₁ * B₂) + y₁ * x₂ * (A₂ * B₁)))
    * ((x₂ * A₂ + y₂ * B₂) * e₁ + e₂)

/-- **Степень пары.** Если `u + w = S/R`, `u·w = P/R` и тройка `(R, S, P)` примитивна, то
`ht u + ht w = max(deg R, deg S, deg P)`. -/
lemma ht_pair {u w : RatFunc F} {R S P : F[X]} (hR : R ≠ 0)
    (hprim : ∃ a b c : F[X], a * R + b * S + c * P = 1)
    (hs : u + w = ι S / ι R) (hp : u * w = ι P / ι R) :
    ht u + ht w = max R.natDegree (max S.natDegree P.natDegree) := by
  have hinj := RatFunc.algebraMap_injective F
  have hB₁ : u.denom ≠ 0 := RatFunc.denom_ne_zero u
  have hB₂ : w.denom ≠ 0 := RatFunc.denom_ne_zero w
  have hιB₁ : ι u.denom ≠ 0 := (map_ne_zero_iff _ hinj).mpr hB₁
  have hιB₂ : ι w.denom ≠ 0 := (map_ne_zero_iff _ hinj).mpr hB₂
  have hιR : ι R ≠ 0 := (map_ne_zero_iff _ hinj).mpr hR
  have e1 : u = ι u.num / ι u.denom := (RatFunc.num_div_denom u).symm
  have e2 : w = ι w.num / ι w.denom := (RatFunc.num_div_denom w).symm
  have hS : (u.num * w.denom + w.num * u.denom) * R = S * (u.denom * w.denom) := by
    apply hinj
    simp only [map_mul, map_add]
    have h := hs
    rw [e1, e2, div_add_div _ _ hιB₁ hιB₂, div_eq_div_iff (mul_ne_zero hιB₁ hιB₂) hιR] at h
    linear_combination h
  have hP : (u.num * w.num) * R = P * (u.denom * w.denom) := by
    apply hinj
    simp only [map_mul]
    have h := hp
    rw [e1, e2, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hιB₁ hιB₂) hιR] at h
    linear_combination h
  obtain ⟨a, b, c, h1⟩ := prim_pair (RatFunc.isCoprime_num_denom u) (RatFunc.isCoprime_num_denom w)
  obtain ⟨a', b', c', h0⟩ := hprim
  have dv1 : u.denom * w.denom ∣ R :=
    ⟨a * R + b * S + c * P, by linear_combination (-R) * h1 + b * hS + c * hP⟩
  have dv0 : R ∣ u.denom * w.denom :=
    ⟨a' * (u.denom * w.denom) + b' * (u.num * w.denom + w.num * u.denom) + c' * (u.num * w.num),
      by linear_combination (-(u.denom * w.denom)) * h0 - b' * hS - c' * hP⟩
  have hR₁ : u.denom * w.denom ≠ 0 := mul_ne_zero hB₁ hB₂
  have degR : (u.denom * w.denom).natDegree = R.natDegree := natDegree_eq_of_dvd_dvd dv1 dv0
  have degS : (u.num * w.denom + w.num * u.denom).natDegree = S.natDegree :=
    natDegree_eq_of_mul_eq hR hR₁ degR.symm hS
  have degP : (u.num * w.num).natDegree = P.natDegree :=
    natDegree_eq_of_mul_eq hR hR₁ degR.symm hP
  rw [← degR, ← degS, ← degP]
  unfold ht
  exact (max_natDegree_pair (le_max_left _ _) (le_max_right _ _) (le_max_left _ _)
    (le_max_right _ _) (coeff_max_ne_zero hB₁) (coeff_max_ne_zero hB₂)).symm

lemma ht_algebraMap (p : F[X]) : ht (ι p) = p.natDegree := by
  unfold ht
  rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, natDegree_one]
  exact max_eq_left (Nat.zero_le _)

end Height

/-! ## Многочлены шага: `x(P + P₀) + x(P − P₀) = S/R`, `x(P + P₀)·x(P − P₀) = P/R` -/

section Step

variable {F : Type*} [Field F] (a₂ a₄ a₆ : F)

/-- `f(t)` как многочлен. -/
noncomputable def fP : F[X] := X ^ 3 + C a₂ * X ^ 2 + C a₄ * X + C a₆

/-- Знаменатель шага: `(A − tB)²`. -/
noncomputable def Rp (A B : F[X]) : F[X] := (A - X * B) ^ 2

/-- Числитель суммы. -/
noncomputable def Sp (A B : F[X]) : F[X] :=
  2 * (X * A * (A + X * B) + 2 * C a₂ * X * A * B + C a₄ * (A + X * B) * B + 2 * C a₆ * B ^ 2)

/-- Числитель произведения. -/
noncomputable def Pp (A B : F[X]) : F[X] :=
  (X * A - C a₄ * B) ^ 2 - 4 * C a₆ * (A + (X + C a₂) * B) * B

/-- Учетверённый дискриминант кубики `f`; `Δ(E) = 4·disc4`. -/
def disc4 : F :=
  4 * (-4 * a₂ ^ 3 * a₆ + a₂ ^ 2 * a₄ ^ 2 + 18 * a₂ * a₄ * a₆ - 4 * a₄ ^ 3 - 27 * a₆ ^ 2)

/-- Примитивность тройки шага: следствие взаимной простоты `f` и числителя удвоения. -/
lemma prim_step (hd : disc4 a₂ a₄ a₆ ≠ 0) {A B : F[X]} (h : IsCoprime A B) :
    ∃ a b c : F[X], a * Rp A B + b * Sp a₂ a₄ a₆ A B + c * Pp a₂ a₄ a₆ A B = 1 := by
  obtain ⟨x, y, e⟩ := h
  have hD : IsCoprime (A - X * B) B := ⟨x, y + x * X, by linear_combination e⟩
  obtain ⟨p, q, hpq⟩ : IsCoprime ((A - X * B) ^ 2) (B ^ 4) := hD.pow
  -- константа и обратная к ней
  have hc : (C (disc4 a₂ a₄ a₆) : F[X]) * C (disc4 a₂ a₄ a₆)⁻¹ = 1 := by
    rw [← C_mul, mul_inv_cancel₀ hd, C_1]
  have hcP : (C (disc4 a₂ a₄ a₆) : F[X]) = 4 * (-4 * C a₂ ^ 3 * C a₆ + C a₂ ^ 2 * C a₄ ^ 2
      + 18 * C a₂ * C a₄ * C a₆ - 4 * C a₄ ^ 3 - 27 * C a₆ ^ 2) := by
    simp only [disc4, map_mul, map_add, map_sub, map_pow, map_neg, map_ofNat]
  obtain ⟨M, hM⟩ : ∃ M : F[X],
      4 * (-3 * X ^ 2 - 2 * C a₂ * X + C a₂ ^ 2 - 4 * C a₄) * Pp a₂ a₄ a₆ A B
        + (3 * X ^ 3 - C a₂ * X ^ 2 - 5 * C a₄ * X + 2 * C a₂ * C a₄ - 27 * C a₆) * Sp a₂ a₄ a₆ A B
      = C (disc4 a₂ a₄ a₆) * B ^ 2 + (A - X * B) * M := by
    refine ⟨4 * (-3 * X ^ 2 - 2 * C a₂ * X + C a₂ ^ 2 - 4 * C a₄)
          * (X ^ 2 * (A - X * B) + 2 * X * (X ^ 2 - C a₄) * B - 4 * C a₆ * B)
        + (3 * X ^ 3 - C a₂ * X ^ 2 - 5 * C a₄ * X + 2 * C a₂ * C a₄ - 27 * C a₆)
          * (2 * (X * (A - X * B) + 3 * X ^ 2 * B + 2 * C a₂ * X * B + C a₄ * B)), ?_⟩
    rw [hcP]
    unfold Pp Sp
    ring
  refine ⟨C (disc4 a₂ a₄ a₆)⁻¹ ^ 2 * (C (disc4 a₂ a₄ a₆) ^ 2 * p + q * M ^ 2),
    C (disc4 a₂ a₄ a₆)⁻¹ ^ 2 * q * (C (disc4 a₂ a₄ a₆) * B ^ 2 - (A - X * B) * M)
      * (3 * X ^ 3 - C a₂ * X ^ 2 - 5 * C a₄ * X + 2 * C a₂ * C a₄ - 27 * C a₆),
    C (disc4 a₂ a₄ a₆)⁻¹ ^ 2 * q * (C (disc4 a₂ a₄ a₆) * B ^ 2 - (A - X * B) * M)
      * (4 * (-3 * X ^ 2 - 2 * C a₂ * X + C a₂ ^ 2 - 4 * C a₄)), ?_⟩
  unfold Rp
  linear_combination
    (C (disc4 a₂ a₄ a₆)⁻¹ ^ 2 * q * (C (disc4 a₂ a₄ a₆) * B ^ 2 - (A - X * B) * M)) * hM
    + (C (disc4 a₂ a₄ a₆)⁻¹ ^ 2 * C (disc4 a₂ a₄ a₆) ^ 2) * hpq
    + (C (disc4 a₂ a₄ a₆) * C (disc4 a₂ a₄ a₆)⁻¹ + 1) * hc

/-- Степени тройки шага: `max(deg R, deg S, deg P) = 2m + 2`, где `m = max(deg A, deg B)`. -/
lemma step_degree {A B : F[X]} {m : ℕ} (a1 : A.natDegree ≤ m) (b1 : B.natDegree ≤ m)
    (c : A.coeff m ≠ 0 ∨ B.coeff m ≠ 0) :
    max (Rp A B).natDegree (max (Sp a₂ a₄ a₆ A B).natDegree (Pp a₂ a₄ a₆ A B).natDegree)
      = 2 * m + 2 := by
  have hD : (A - X * B).natDegree ≤ m + 1 := by
    compute_degree
    omega
  have hT : (X * A - C a₄ * B).natDegree ≤ m + 1 := by
    compute_degree
    omega
  have hL : (4 * C a₆ * (A + (X + C a₂) * B) * B).natDegree ≤ 2 * m + 1 := by
    compute_degree
    omega
  have hB1 : B.coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hA1 : A.coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have cD : (A - X * B).coeff (m + 1) = -B.coeff m := by
    rw [coeff_sub, coeff_X_mul, hA1, zero_sub]
  have cT : (X * A - C a₄ * B).coeff (m + 1) = A.coeff m := by
    rw [coeff_sub, coeff_X_mul, coeff_C_mul, hB1, mul_zero, sub_zero]
  have cR : (Rp A B).coeff (2 * m + 2) = B.coeff m ^ 2 := by
    unfold Rp
    rw [pow_two, show 2 * m + 2 = (m + 1) + (m + 1) by ring,
      coeff_mul_add_eq_of_natDegree_le hD hD, cD]
    ring
  have cP : (Pp a₂ a₄ a₆ A B).coeff (2 * m + 2) = A.coeff m ^ 2 := by
    unfold Pp
    rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hL (by omega)), sub_zero,
      pow_two, show 2 * m + 2 = (m + 1) + (m + 1) by ring,
      coeff_mul_add_eq_of_natDegree_le hT hT, cT]
    ring
  apply le_antisymm
  · refine max_le ?_ (max_le ?_ ?_)
    · unfold Rp
      compute_degree
      omega
    · unfold Sp
      compute_degree
      omega
    · unfold Pp
      compute_degree
      omega
  · rcases c with ha | hb
    · refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
      exact le_natDegree_of_ne_zero (by rw [cP]; exact pow_ne_zero 2 ha)
    · refine le_trans ?_ (le_max_left _ _)
      exact le_natDegree_of_ne_zero (by rw [cR]; exact pow_ne_zero 2 hb)

end Step

/-! ## Формулы суммы и произведения абсцисс `P ± P₀` -/

section Chord

variable {K : Type*} [Field K]

lemma chord_sum (c2 c4 c6 : K) {x1 x0 y1 y0 : K} (hx : x1 ≠ x0)
    (h1 : y1 ^ 2 = x1 ^ 3 + c2 * x1 ^ 2 + c4 * x1 + c6)
    (h0 : y0 ^ 2 = x0 ^ 3 + c2 * x0 ^ 2 + c4 * x0 + c6) :
    (((y1 - y0) / (x1 - x0)) ^ 2 - c2 - x1 - x0) + (((y1 + y0) / (x1 - x0)) ^ 2 - c2 - x1 - x0)
      = 2 * (x1 * x0 * (x1 + x0) + 2 * c2 * x1 * x0 + c4 * (x1 + x0) + 2 * c6)
        / (x1 - x0) ^ 2 := by
  have hd : x1 - x0 ≠ 0 := sub_ne_zero.mpr hx
  have hm : (y1 - y0) / (x1 - x0) * (x1 - x0) = y1 - y0 := div_mul_cancel₀ _ hd
  have hn : (y1 + y0) / (x1 - x0) * (x1 - x0) = y1 + y0 := div_mul_cancel₀ _ hd
  rw [eq_div_iff (pow_ne_zero 2 hd)]
  generalize (y1 - y0) / (x1 - x0) = m at hm ⊢
  generalize (y1 + y0) / (x1 - x0) = n at hn ⊢
  linear_combination (m * (x1 - x0) + (y1 - y0)) * hm + (n * (x1 - x0) + (y1 + y0)) * hn
    + 2 * h1 + 2 * h0

lemma chord_prod (c2 c4 c6 : K) {x1 x0 y1 y0 : K} (hx : x1 ≠ x0)
    (h1 : y1 ^ 2 = x1 ^ 3 + c2 * x1 ^ 2 + c4 * x1 + c6)
    (h0 : y0 ^ 2 = x0 ^ 3 + c2 * x0 ^ 2 + c4 * x0 + c6) :
    (((y1 - y0) / (x1 - x0)) ^ 2 - c2 - x1 - x0) * (((y1 + y0) / (x1 - x0)) ^ 2 - c2 - x1 - x0)
      = ((x1 * x0 - c4) ^ 2 - 4 * c6 * (x1 + x0 + c2)) / (x1 - x0) ^ 2 := by
  have hd : x1 - x0 ≠ 0 := sub_ne_zero.mpr hx
  have hm : (y1 - y0) / (x1 - x0) * (x1 - x0) = y1 - y0 := div_mul_cancel₀ _ hd
  have hn : (y1 + y0) / (x1 - x0) * (x1 - x0) = y1 + y0 := div_mul_cancel₀ _ hd
  rw [eq_div_iff (pow_ne_zero 2 hd)]
  generalize (y1 - y0) / (x1 - x0) = m at hm ⊢
  generalize (y1 + y0) / (x1 - x0) = n at hn ⊢
  apply mul_right_cancel₀ (pow_ne_zero 2 hd)
  linear_combination
    ((m * (x1 - x0) + (y1 - y0)) * (n ^ 2 * (x1 - x0) ^ 2 - (c2 + x1 + x0) * (x1 - x0) ^ 2)) * hm
    + ((n * (x1 - x0) + (y1 + y0)) * ((y1 - y0) ^ 2 - (c2 + x1 + x0) * (x1 - x0) ^ 2)) * hn
    + ((y0 ^ 2 - y1 ^ 2 + (x0 ^ 3 + c2 * x0 ^ 2 + c4 * x0 + c6)
        - (x1 ^ 3 + c2 * x1 ^ 2 + c4 * x1 + c6)) - 2 * (c2 + x1 + x0) * (x1 - x0) ^ 2) * h0
    + (-(y0 ^ 2 - y1 ^ 2 + (x0 ^ 3 + c2 * x0 ^ 2 + c4 * x0 + c6)
        - (x1 ^ 3 + c2 * x1 ^ 2 + c4 * x1 + c6)) - 2 * (c2 + x1 + x0) * (x1 - x0) ^ 2) * h1

lemma sum_subst {l t a b α₂ α₄ α₆ : K} (hl : l ≠ 0) (hb : b ≠ 0) (_hne : a - t * b ≠ 0) :
    2 * (l * (a / b) * (l * t) * (l * (a / b) + l * t) + 2 * (α₂ * l) * (l * (a / b)) * (l * t)
        + α₄ * l ^ 2 * (l * (a / b) + l * t) + 2 * (α₆ * l ^ 3)) / (l * (a / b) - l * t) ^ 2 / l
      = 2 * (t * a * (a + t * b) + 2 * α₂ * t * a * b + α₄ * (a + t * b) * b + 2 * α₆ * b ^ 2)
        / (a - t * b) ^ 2 := by
  have h1 : l * (a / b) - l * t = l * (a - t * b) / b := by
    field_simp
  rw [h1]
  field_simp

lemma prod_subst {l t a b α₂ α₄ α₆ : K} (hl : l ≠ 0) (hb : b ≠ 0) (_hne : a - t * b ≠ 0) :
    ((l * (a / b) * (l * t) - α₄ * l ^ 2) ^ 2
        - 4 * (α₆ * l ^ 3) * (l * (a / b) + l * t + α₂ * l)) / (l * (a / b) - l * t) ^ 2 / (l * l)
      = ((t * a - α₄ * b) ^ 2 - 4 * α₆ * (a + (t + α₂) * b) * b) / (a - t * b) ^ 2 := by
  have h1 : l * (a / b) - l * t = l * (a - t * b) / b := by
    field_simp
  rw [h1]
  field_simp
  ring

end Chord

/-! ## Подкрученная кривая над `F(t)` и шаг рекурсии -/

section Twist

open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)

local notation "ι" => algebraMap F[X] (RatFunc F)

noncomputable local instance instDecEqRatFunc : DecidableEq (RatFunc F) := Classical.decEq _

/-- `f(t)` для кривой `W`. -/
noncomputable def fW : F[X] := fP W.a₂ W.a₄ W.a₆

/-- `λ = f(t)` как элемент `F(t)`. -/
noncomputable def lam : RatFunc F := ι (fW W)

/-- Подкрутка `Y² = X³ + a₂λX² + a₄λ²X + a₆λ³`; в координате `x = X/λ` это `λ·y² = f(x)`. -/
noncomputable def twist : WeierstrassCurve.Affine (RatFunc F) :=
  ({ a₁ := 0, a₂ := ι (C W.a₂) * lam W, a₃ := 0, a₄ := ι (C W.a₄) * lam W ^ 2,
     a₆ := ι (C W.a₆) * lam W ^ 3 } : WeierstrassCurve (RatFunc F))

lemma fW_natDegree : (fW W).natDegree = 3 := by
  unfold fW fP
  compute_degree!

lemma fW_ne_zero : fW W ≠ 0 :=
  ne_zero_of_natDegree_gt (n := 0) (by rw [fW_natDegree]; norm_num)

lemma lam_ne_zero : lam W ≠ 0 :=
  (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr (fW_ne_zero W)

lemma lam_eq : lam W = ι X ^ 3 + ι (C W.a₂) * ι X ^ 2 + ι (C W.a₄) * ι X + ι (C W.a₆) := by
  simp only [lam, fW, fP, map_add, map_mul, map_pow]

lemma twist_equation_iff' (x y : RatFunc F) :
    (twist W).Equation x y ↔
      y ^ 2 = x ^ 3 + ι (C W.a₂) * lam W * x ^ 2 + ι (C W.a₄) * lam W ^ 2 * x
        + ι (C W.a₆) * lam W ^ 3 := by
  rw [equation_iff]
  simp only [twist]
  constructor <;> intro h <;> linear_combination h

lemma C_disc4 : (C (disc4 W.a₂ W.a₄ W.a₆) : F[X]) = 4 * (-4 * C W.a₂ ^ 3 * C W.a₆
    + C W.a₂ ^ 2 * C W.a₄ ^ 2 + 18 * C W.a₂ * C W.a₄ * C W.a₆ - 4 * C W.a₄ ^ 3
    - 27 * C W.a₆ ^ 2) := by
  simp only [disc4, map_mul, map_add, map_sub, map_pow, map_neg, map_ofNat]

lemma twist_Δ : (twist W).Δ = lam W ^ 6 * (4 * ι (C (disc4 W.a₂ W.a₄ W.a₆))) := by
  rw [C_disc4]
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, twist, map_mul, map_add, map_sub, map_pow, map_neg, map_ofNat]
  ring

lemma two_ne_zero_K (h2 : (2 : F) ≠ 0) : (2 : RatFunc F) ≠ 0 := by
  have hp : (2 : F[X]) ≠ 0 := by
    have h : (2 : F[X]) = C (2 : F) := (map_ofNat C 2).symm
    rw [h]
    exact C_ne_zero.mpr h2
  have h : (2 : RatFunc F) = ι (2 : F[X]) := (map_ofNat ι 2).symm
  rw [h]
  exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr hp

lemma twist_Δ_ne_zero (h2 : (2 : F) ≠ 0) (hd : disc4 W.a₂ W.a₄ W.a₆ ≠ 0) : (twist W).Δ ≠ 0 := by
  rw [twist_Δ]
  refine mul_ne_zero (pow_ne_zero 6 (lam_ne_zero W)) (mul_ne_zero ?_ ?_)
  · have h : (4 : RatFunc F) = 2 * 2 := by norm_num
    rw [h]
    exact mul_ne_zero (two_ne_zero_K h2) (two_ne_zero_K h2)
  · exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr (C_ne_zero.mpr hd)

lemma P0_equation : (twist W).Equation (lam W * ι X) (lam W ^ 2) := by
  rw [twist_equation_iff']
  linear_combination (lam W ^ 3) * lam_eq W

/-- Степень абсциссы `x = X/λ` точки; `0` для бесконечной точки. -/
noncomputable def ptHt : (twist W).Point → ℕ
  | .zero => 0
  | .some x _ _ => ht (x / lam W)

lemma ptHt_neg (P : (twist W).Point) : ptHt W (-P) = ptHt W P := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

lemma negY_twist (x y : RatFunc F) : (twist W).negY x y = -y := by
  simp [negY, twist]

variable [(twist W).IsElliptic]

/-- Точка `P₀ = (t, 1)` в координатах Вейерштрасса: `(λt, λ²)`. -/
noncomputable def P0 : (twist W).Point :=
  .some (lam W * ι X) (lam W ^ 2) (equation_iff_nonsingular.mp (P0_equation W))

lemma ptHt_P0 : ptHt W (P0 W) = 1 := by
  show ht (lam W * ι X / lam W) = 1
  rw [mul_div_cancel_left₀ _ (lam_ne_zero W), ht_algebraMap, natDegree_X]

/-- Числитель формулы удвоения: `x(2P₀) = φ(t)/(4f(t))`. -/
noncomputable def phiW : F[X] :=
  X ^ 4 - 2 * C W.a₄ * X ^ 2 - 8 * C W.a₆ * X - 4 * C W.a₂ * C W.a₆ + C W.a₄ ^ 2

omit [(twist W).IsElliptic] in
lemma phiW_natDegree : (phiW W).natDegree = 4 := by
  unfold phiW
  compute_degree!

omit [(twist W).IsElliptic] in
lemma isCoprime_phiW (hd : disc4 W.a₂ W.a₄ W.a₆ ≠ 0) : IsCoprime (phiW W) (4 * fW W) := by
  have hc : (C (disc4 W.a₂ W.a₄ W.a₆) : F[X]) * C (disc4 W.a₂ W.a₄ W.a₆)⁻¹ = 1 := by
    rw [← C_mul, mul_inv_cancel₀ hd, C_1]
  have hid : 4 * (-3 * X ^ 2 - 2 * C W.a₂ * X + C W.a₂ ^ 2 - 4 * C W.a₄) * phiW W
      + (3 * X ^ 3 - C W.a₂ * X ^ 2 - 5 * C W.a₄ * X + 2 * C W.a₂ * C W.a₄ - 27 * C W.a₆)
        * (4 * fW W) = C (disc4 W.a₂ W.a₄ W.a₆) := by
    rw [C_disc4]
    simp only [phiW, fW, fP]
    ring
  refine ⟨C (disc4 W.a₂ W.a₄ W.a₆)⁻¹
      * (4 * (-3 * X ^ 2 - 2 * C W.a₂ * X + C W.a₂ ^ 2 - 4 * C W.a₄)),
    C (disc4 W.a₂ W.a₄ W.a₆)⁻¹
      * (3 * X ^ 3 - C W.a₂ * X ^ 2 - 5 * C W.a₄ * X + 2 * C W.a₂ * C W.a₄ - 27 * C W.a₆), ?_⟩
  linear_combination (C (disc4 W.a₂ W.a₄ W.a₆)⁻¹) * hid + hc

/-- `ht x(2P₀) = 4`. -/
lemma ptHt_two_P0 (h2 : (2 : F) ≠ 0) (hd : disc4 W.a₂ W.a₄ W.a₆ ≠ 0) :
    ptHt W (P0 W + P0 W) = 4 := by
  have hl := lam_ne_zero W
  have h2K := two_ne_zero_K h2
  have hinj := RatFunc.algebraMap_injective F
  have hy : lam W ^ 2 ≠ (twist W).negY (lam W * ι X) (lam W ^ 2) := by
    rw [negY_twist]
    intro h
    have h' : (2 : RatFunc F) * lam W ^ 2 = 0 := by linear_combination h
    exact (mul_ne_zero h2K (pow_ne_zero 2 hl)) h'
  unfold P0
  rw [Point.add_self_of_Y_ne hy]
  show ht ((twist W).addX (lam W * ι X) (lam W * ι X)
      ((twist W).slope (lam W * ι X) (lam W * ι X) (lam W ^ 2) (lam W ^ 2)) / lam W) = 4
  rw [slope_of_Y_ne rfl hy, negY_twist]
  have h4 : (4 : F[X]) = C (4 : F) := (map_ofNat C 4).symm
  have h4F : (4 : F) ≠ 0 := by
    have h : (4 : F) = 2 * 2 := by norm_num
    rw [h]
    exact mul_ne_zero h2 h2
  have hden : (4 * fW W) ≠ 0 := mul_ne_zero (by rw [h4]; exact C_ne_zero.mpr h4F) (fW_ne_zero W)
  have h4K : (4 : RatFunc F) ≠ 0 := by
    have h : (4 : RatFunc F) = 2 * 2 := by norm_num
    rw [h]
    exact mul_ne_zero h2K h2K
  have e4 : ι (4 * fW W) = 4 * lam W := by
    rw [map_mul, map_ofNat]
    rfl
  have eφ : ι (phiW W) = ι X ^ 4 - 2 * ι (C W.a₄) * ι X ^ 2 - 8 * ι (C W.a₆) * ι X
      - 4 * ι (C W.a₂) * ι (C W.a₆) + ι (C W.a₄) ^ 2 := by
    simp only [phiW, map_sub, map_add, map_mul, map_pow, map_ofNat]
  have hslope : (3 * (lam W * ι X) ^ 2 + 2 * (twist W).a₂ * (lam W * ι X) + (twist W).a₄
        - (twist W).a₁ * lam W ^ 2) / (lam W ^ 2 - -lam W ^ 2)
      = (3 * ι X ^ 2 + 2 * ι (C W.a₂) * ι X + ι (C W.a₄)) / 2 := by
    have hne : lam W ^ 2 - -lam W ^ 2 ≠ 0 := by
      rw [sub_neg_eq_add, ← two_mul]
      exact mul_ne_zero h2K (pow_ne_zero 2 hl)
    simp only [twist]
    rw [div_eq_div_iff hne h2K]
    ring
  have key : (twist W).addX (lam W * ι X) (lam W * ι X)
      ((3 * ι X ^ 2 + 2 * ι (C W.a₂) * ι X + ι (C W.a₄)) / 2) / lam W
      = ι (phiW W) / ι (4 * fW W) := by
    rw [e4, eφ, div_eq_div_iff hl (mul_ne_zero h4K hl)]
    simp only [addX, twist]
    field_simp
    rw [lam_eq W]
    ring
  rw [hslope, key, ht_div (isCoprime_phiW W hd) hden, phiW_natDegree, h4,
    natDegree_C_mul h4F, fW_natDegree]
  rfl

/-- Шаг рекурсии в общем положении: `x(P) ≠ t`. -/
lemma twist_step_aux (hd : disc4 W.a₂ W.a₄ W.a₆ ≠ 0) {X1 Y1 : RatFunc F}
    (h : (twist W).Nonsingular X1 Y1) (hx : X1 ≠ lam W * ι X) {A B : F[X]}
    (hcop : IsCoprime A B) (hB : B ≠ 0) (hX1 : X1 = lam W * (ι A / ι B)) :
    ptHt W (Point.some X1 Y1 h + P0 W) + ptHt W (Point.some X1 Y1 h - P0 W)
      = 2 * max A.natDegree B.natDegree + 2 := by
  subst hX1
  have hl := lam_ne_zero W
  have hinj := RatFunc.algebraMap_injective F
  have hιB : ι B ≠ 0 := (map_ne_zero_iff _ hinj).mpr hB
  have hne : ι A - ι X * ι B ≠ 0 := by
    intro h0
    apply hx
    rw [sub_eq_zero.mp h0, mul_div_cancel_right₀ _ hιB]
  have hR : Rp A B ≠ 0 := by
    unfold Rp
    refine pow_ne_zero 2 fun h0 => hne ?_
    rw [← map_mul, ← map_sub, h0, map_zero]
  have eq1 := (twist_equation_iff' W _ _).mp h.1
  have eq0 := (twist_equation_iff' W _ _).mp (P0_equation W)
  have hs := chord_sum (ι (C W.a₂) * lam W) (ι (C W.a₄) * lam W ^ 2) (ι (C W.a₆) * lam W ^ 3)
    hx eq1 eq0
  have hp := chord_prod (ι (C W.a₂) * lam W) (ι (C W.a₄) * lam W ^ 2) (ι (C W.a₆) * lam W ^ 3)
    hx eq1 eq0
  have eS : ι (Sp W.a₂ W.a₄ W.a₆ A B) = 2 * (ι X * ι A * (ι A + ι X * ι B)
      + 2 * ι (C W.a₂) * ι X * ι A * ι B + ι (C W.a₄) * (ι A + ι X * ι B) * ι B
      + 2 * ι (C W.a₆) * ι B ^ 2) := by
    simp only [Sp, map_mul, map_add, map_pow, map_ofNat]
  have eP : ι (Pp W.a₂ W.a₄ W.a₆ A B) = (ι X * ι A - ι (C W.a₄) * ι B) ^ 2
      - 4 * ι (C W.a₆) * (ι A + (ι X + ι (C W.a₂)) * ι B) * ι B := by
    simp only [Pp, map_mul, map_add, map_sub, map_pow, map_ofNat]
  have eR : ι (Rp A B) = (ι A - ι X * ι B) ^ 2 := by
    simp only [Rp, map_mul, map_sub, map_pow]
  rw [sub_eq_add_neg]
  unfold P0
  rw [Point.neg_some, Point.add_of_X_ne hx, Point.add_of_X_ne hx]
  show ht ((twist W).addX (lam W * (ι A / ι B)) (lam W * ι X)
        ((twist W).slope (lam W * (ι A / ι B)) (lam W * ι X) Y1 (lam W ^ 2)) / lam W)
      + ht ((twist W).addX (lam W * (ι A / ι B)) (lam W * ι X)
        ((twist W).slope (lam W * (ι A / ι B)) (lam W * ι X) Y1
          ((twist W).negY (lam W * ι X) (lam W ^ 2))) / lam W)
      = 2 * max A.natDegree B.natDegree + 2
  rw [slope_of_X_ne hx, slope_of_X_ne hx, negY_twist]
  have hU : (twist W).addX (lam W * (ι A / ι B)) (lam W * ι X)
        ((Y1 - lam W ^ 2) / (lam W * (ι A / ι B) - lam W * ι X))
      = ((Y1 - lam W ^ 2) / (lam W * (ι A / ι B) - lam W * ι X)) ^ 2 - ι (C W.a₂) * lam W
        - lam W * (ι A / ι B) - lam W * ι X := by
    simp only [addX, twist]
    ring
  have hV : (twist W).addX (lam W * (ι A / ι B)) (lam W * ι X)
        ((Y1 - -lam W ^ 2) / (lam W * (ι A / ι B) - lam W * ι X))
      = ((Y1 + lam W ^ 2) / (lam W * (ι A / ι B) - lam W * ι X)) ^ 2 - ι (C W.a₂) * lam W
        - lam W * (ι A / ι B) - lam W * ι X := by
    simp only [addX, twist]
    ring
  rw [hU, hV]
  have hsum : (((Y1 - lam W ^ 2) / (lam W * (ι A / ι B) - lam W * ι X)) ^ 2 - ι (C W.a₂) * lam W
        - lam W * (ι A / ι B) - lam W * ι X) / lam W
      + (((Y1 + lam W ^ 2) / (lam W * (ι A / ι B) - lam W * ι X)) ^ 2 - ι (C W.a₂) * lam W
        - lam W * (ι A / ι B) - lam W * ι X) / lam W
      = ι (Sp W.a₂ W.a₄ W.a₆ A B) / ι (Rp A B) := by
    rw [← add_div, hs, eS, eR]
    exact sum_subst hl hιB hne
  have hprod : (((Y1 - lam W ^ 2) / (lam W * (ι A / ι B) - lam W * ι X)) ^ 2 - ι (C W.a₂) * lam W
        - lam W * (ι A / ι B) - lam W * ι X) / lam W
      * ((((Y1 + lam W ^ 2) / (lam W * (ι A / ι B) - lam W * ι X)) ^ 2 - ι (C W.a₂) * lam W
        - lam W * (ι A / ι B) - lam W * ι X) / lam W)
      = ι (Pp W.a₂ W.a₄ W.a₆ A B) / ι (Rp A B) := by
    rw [div_mul_div_comm, hp, eP, eR]
    exact prod_subst hl hιB hne
  rw [ht_pair hR (prim_step W.a₂ W.a₄ W.a₆ hd hcop) hsum hprod]
  exact step_degree W.a₂ W.a₄ W.a₆ (le_max_left _ _) (le_max_right _ _) (coeff_max_ne_zero hB)

/-- **Шаг рекурсии Манина.** Для любой точки `P` подкрученной кривой
`ht x(P + P₀) + ht x(P − P₀) = 2·ht x(P) + 2`. -/
theorem twist_step (h2 : (2 : F) ≠ 0) (hd : disc4 W.a₂ W.a₄ W.a₆ ≠ 0) (P : (twist W).Point) :
    ptHt W (P + P0 W) + ptHt W (P - P0 W) = 2 * ptHt W P + 2 := by
  rcases P with _ | ⟨X1, Y1, h⟩
  · have h0 : (Point.zero : (twist W).Point) = 0 := rfl
    rw [h0, zero_add, zero_sub, ptHt_neg, ptHt_P0]
    rfl
  · by_cases hx : X1 = lam W * ι X
    · subst hx
      have eq1 := (twist_equation_iff' W _ _).mp h.1
      have eq0 := (twist_equation_iff' W _ _).mp (P0_equation W)
      have hY : (Y1 - lam W ^ 2) * (Y1 + lam W ^ 2) = 0 := by linear_combination eq1 - eq0
      rcases mul_eq_zero.mp hY with hY | hY
      · have hY' : Y1 = lam W ^ 2 := sub_eq_zero.mp hY
        subst hY'
        have hP : (Point.some _ _ h : (twist W).Point) = P0 W := rfl
        rw [hP, sub_self, ptHt_two_P0 W h2 hd, ptHt_P0]
        rfl
      · have hY' : Y1 = (twist W).negY (lam W * ι X) (lam W ^ 2) := by
          rw [negY_twist]
          exact eq_neg_of_add_eq_zero_left hY
        subst hY'
        have hP : (Point.some _ _ h : (twist W).Point) = -P0 W := rfl
        rw [hP, neg_add_cancel, ← neg_add', ptHt_neg, ptHt_neg, ptHt_two_P0 W h2 hd, ptHt_P0]
        rfl
    · have hl := lam_ne_zero W
      have hX1 : X1 = lam W * (ι (X1 / lam W).num / ι (X1 / lam W).denom) := by
        rw [RatFunc.num_div_denom, mul_div_cancel₀ _ hl]
      exact twist_step_aux W hd h hx (RatFunc.isCoprime_num_denom _) (RatFunc.denom_ne_zero _) hX1

end Twist

/-! ## Конечное поле: точка Фробениуса и базовые значения -/

section Finite

open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] (W : WeierstrassCurve.Affine F)

local notation "ι" => algebraMap F[X] (RatFunc F)

attribute [local instance] instDecEqRatFunc

omit [DecidableEq F] in
lemma prod_X_sub_C_card : ∏ α : F, (X - C α) = (X ^ Fintype.card F - X : F[X]) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hmonic : (X ^ Fintype.card F - X : F[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hq)
  have hdeg : (X ^ Fintype.card F - X : F[X]).natDegree = Fintype.card F := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow, natDegree_X]; exact hq),
      natDegree_X_pow]
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic
    (by rw [FiniteField.roots_X_pow_card_sub_X, hdeg]; rfl)
  rw [FiniteField.roots_X_pow_card_sub_X] at h
  exact h

omit [DecidableEq F] in
lemma fW_pow_card : fW W ^ Fintype.card F = (X ^ Fintype.card F) ^ 3
    + C W.a₂ * (X ^ Fintype.card F) ^ 2 + C W.a₄ * X ^ Fintype.card F + C W.a₆ := by
  rw [← FiniteField.Polynomial.expand_card]
  simp only [fW, fP, map_add, map_mul, map_pow, expand_X, expand_C]

omit [Fintype F] [DecidableEq F] in
lemma eval_fW (α : F) : (fW W).eval α = fcub W α := by
  simp [fW, fP, fcub]

/-- Числитель абсциссы точки `Q + P₀` до сокращения. -/
noncomputable def Nb : F[X] :=
  fW W * (fW W ^ (Fintype.card F / 2) - 1) ^ 2
    - (X ^ Fintype.card F - X) ^ 2 * (X ^ Fintype.card F + X + C W.a₂)

/-- Кратность сокращения в точке `α`: `1 + χ(f(α)) ∈ {0, 1, 2}`. -/
def eexp (α : F) : ℕ := (1 + quadraticChar F (fcub W α)).toNat

omit [DecidableEq F] in
lemma root_dvd (α : F) : (X - C α) ∣ (X ^ Fintype.card F - X : F[X]) := by
  rw [dvd_iff_isRoot]
  simp [FiniteField.pow_card]

omit [DecidableEq F] in
lemma eval_Nb (α : F) :
    (Nb W).eval α = fcub W α * (fcub W α ^ (Fintype.card F / 2) - 1) ^ 2 := by
  simp [Nb, eval_fW, FiniteField.pow_card]

lemma pow_half (hF : ringChar F ≠ 2) (a : F) :
    a ^ (Fintype.card F / 2) = ((quadraticChar F a : ℤ) : F) :=
  (quadraticChar_eq_pow_of_char_ne_two' hF a).symm

lemma eexp_zero {α : F} (h : fcub W α = 0) : eexp W α = 1 := by
  simp [eexp, h]

lemma eexp_one {α : F} (h : quadraticChar F (fcub W α) = 1) : eexp W α = 2 := by
  simp [eexp, h]

lemma eexp_neg_one {α : F} (h : quadraticChar F (fcub W α) = -1) : eexp W α = 0 := by
  simp [eexp, h]

lemma eexp_le (α : F) : eexp W α ≤ 2 := by
  by_cases h0 : fcub W α = 0
  · rw [eexp_zero W h0]
    norm_num
  · rcases quadraticChar_dichotomy h0 with h1 | h1
    · rw [eexp_one W h1]
    · rw [eexp_neg_one W h1]
      norm_num

lemma eexp_cast (α : F) : (eexp W α : ℤ) = 1 + quadraticChar F (fcub W α) := by
  by_cases h0 : fcub W α = 0
  · rw [eexp_zero W h0, h0]
    simp
  · rcases quadraticChar_dichotomy h0 with h1 | h1
    · rw [eexp_one W h1, h1]
      norm_num
    · rw [eexp_neg_one W h1, h1]
      norm_num

lemma dvd_Nb (hF : ringChar F ≠ 2) (α : F) : (X - C α) ^ eexp W α ∣ Nb W := by
  have hLq : (X - C α) ∣ (X ^ Fintype.card F - X : F[X]) := root_dvd α
  have hL2 : (X - C α) ^ 2 ∣ (X ^ Fintype.card F - X) ^ 2 * (X ^ Fintype.card F + X + C W.a₂) :=
    Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hLq 2) _
  by_cases h0 : fcub W α = 0
  · rw [eexp_zero W h0, pow_one]
    have hf : (X - C α) ∣ fW W := by
      rw [dvd_iff_isRoot, IsRoot.def, eval_fW, h0]
    exact dvd_sub (Dvd.dvd.mul_right hf _) ((dvd_pow_self _ two_ne_zero).trans hL2)
  · rcases quadraticChar_dichotomy h0 with h1 | h1
    · rw [eexp_one W h1]
      have hg : (X - C α) ∣ fW W ^ (Fintype.card F / 2) - 1 := by
        rw [dvd_iff_isRoot, IsRoot.def]
        simp [eval_fW, pow_half hF, h1]
      exact dvd_sub (Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hg 2) _) hL2
    · rw [eexp_neg_one W h1, pow_zero]
      exact one_dvd _

lemma not_dvd_Nb [W.IsElliptic] (hF : ringChar F ≠ 2) (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0)
    (α : F) (he : eexp W α < 2) : ¬ (X - C α) ^ (eexp W α + 1) ∣ Nb W := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hLq : (X - C α) ∣ (X ^ Fintype.card F - X : F[X]) := root_dvd α
  have hL2 : (X - C α) ^ 2 ∣ (X ^ Fintype.card F - X) ^ 2 * (X ^ Fintype.card F + X + C W.a₂) :=
    Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hLq 2) _
  have hk : Fintype.card F / 2 ≠ 0 := by
    have h1 := FiniteField.odd_card_of_char_ne_two hF
    have h2 : 1 < Fintype.card F := Fintype.one_lt_card
    omega
  by_cases h0 : fcub W α = 0
  · rw [eexp_zero W h0]
    intro hdvd
    have h1 : (X - C α) ^ 2 ∣ fW W * (fW W ^ (Fintype.card F / 2) - 1) ^ 2 := by
      have h := dvd_add hdvd hL2
      rwa [Nb, sub_add_cancel] at h
    have hng : ¬ (X - C α) ∣ fW W ^ (Fintype.card F / 2) - 1 := by
      rw [dvd_iff_isRoot, IsRoot.def]
      simp [eval_fW, h0, zero_pow hk]
    have hgc : IsCoprime ((X - C α) ^ 2) ((fW W ^ (Fintype.card F / 2) - 1) ^ 2) :=
      IsCoprime.pow ((irreducible_X_sub_C α).coprime_iff_not_dvd.mpr hng)
    obtain ⟨m, hm⟩ := hgc.dvd_of_dvd_mul_right h1
    have hder : (derivative (fW W)).eval α = 0 := by
      rw [hm]
      simp [derivative_mul, derivative_pow]
    have hfd : (derivative (fW W)).eval α = fder W α := by
      simp [fW, fP, fder]
      ring
    exact fder_ne_zero ha1 ha3 h0 (hfd ▸ hder)
  · rcases quadraticChar_dichotomy h0 with h1 | h1
    · rw [eexp_one W h1] at he
      omega
    · rw [eexp_neg_one W h1, zero_add, pow_one, dvd_iff_isRoot, IsRoot.def, eval_Nb,
        pow_half hF, h1]
      push_cast
      have h4 : fcub W α * ((-1 : F) - 1) ^ 2 = 2 * 2 * fcub W α := by ring
      rw [h4]
      exact mul_ne_zero (mul_ne_zero h2 h2) h0

/-- Общий множитель числителя и знаменателя. -/
noncomputable def Gb : F[X] := ∏ α : F, (X - C α) ^ eexp W α

/-- Несократимый знаменатель. -/
noncomputable def Db : F[X] := ∏ α : F, (X - C α) ^ (2 - eexp W α)

lemma Gb_mul_Db : Gb W * Db W = (X ^ Fintype.card F - X) ^ 2 := by
  rw [Gb, Db, ← Finset.prod_mul_distrib, ← prod_X_sub_C_card, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [← pow_add]
  congr 1
  have := eexp_le W α
  omega

lemma Gb_dvd_Nb (hF : ringChar F ≠ 2) : Gb W ∣ Nb W :=
  Fintype.prod_dvd_of_coprime
    (fun _ _ hne => (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit).pow)
    (fun α => dvd_Nb W hF α)

lemma natDegree_Gb : ((Gb W).natDegree : ℤ)
    = Fintype.card F + ∑ α : F, quadraticChar F (fcub W α) := by
  rw [Gb, natDegree_prod_of_monic _ _ (fun α _ => (monic_X_sub_C α).pow _)]
  push_cast
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one, eexp_cast, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [DecidableEq F] in
lemma natDegree_Nb (hF : ringChar F ≠ 2) : (Nb W).natDegree = 2 * Fintype.card F + 1 := by
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card F = 2 * k + 1 := ⟨Fintype.card F / 2, by omega⟩
  have hdiv : Fintype.card F / 2 = k := by omega
  have hk0 : 0 < k := by omega
  have hpow := fW_pow_card W
  have hf : fW W = X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆ := rfl
  unfold Nb
  rw [hdiv]
  rw [hk] at hpow ⊢
  have key : fW W * (fW W ^ k - 1) ^ 2
      - (X ^ (2 * k + 1) - X) ^ 2 * (X ^ (2 * k + 1) + X + C W.a₂)
      = X ^ (4 * k + 3) + (X ^ (2 * k + 3) + 2 * C W.a₂ * X ^ (2 * k + 2) + C W.a₄ * X ^ (2 * k + 1)
        + C W.a₄ * X + 2 * C W.a₆ - 2 * fW W ^ (k + 1)) := by
    linear_combination hpow + hf
  rw [key]
  have hlow : (X ^ (2 * k + 3) + 2 * C W.a₂ * X ^ (2 * k + 2) + C W.a₄ * X ^ (2 * k + 1)
        + C W.a₄ * X + 2 * C W.a₆ - 2 * fW W ^ (k + 1) : F[X]).natDegree ≤ 3 * k + 3 := by
    compute_degree
    rw [fW_natDegree]
    omega
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega), natDegree_X_pow]
  omega

/-- **Базовое значение.** Степень абсциссы `Q + P₀` равна `q + 1 − Σₓ χ(f(x))`. -/
theorem ht_base [W.IsElliptic] (hF : ringChar F ≠ 2) (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) :
    (ht (ι (Nb W) / ι ((X ^ Fintype.card F - X) ^ 2)) : ℤ)
      = Fintype.card F + 1 - ∑ α : F, quadraticChar F (fcub W α) := by
  have hinj := RatFunc.algebraMap_injective F
  obtain ⟨N', hN'⟩ := Gb_dvd_Nb W hF
  have hD := Gb_mul_Db W
  have hG0 : Gb W ≠ 0 :=
    (monic_prod_of_monic _ _ (fun α _ => (monic_X_sub_C α).pow _)).ne_zero
  have hDb0 : Db W ≠ 0 :=
    (monic_prod_of_monic _ _ (fun α _ => (monic_X_sub_C α).pow _)).ne_zero
  have degN := natDegree_Nb W hF
  have hN0 : Nb W ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hN'0 : N' ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hN'
    exact hN0 hN'
  have hcop : IsCoprime N' (Db W) := by
    refine IsCoprime.prod_right fun α _ => ?_
    by_cases he : eexp W α < 2
    · refine IsCoprime.pow_right (IsCoprime.symm ?_)
      rw [(irreducible_X_sub_C α).coprime_iff_not_dvd]
      rintro ⟨m, hm⟩
      apply not_dvd_Nb W hF ha1 ha3 α he
      obtain ⟨G₁, hG₁⟩ : (X - C α) ^ eexp W α ∣ Gb W :=
        Finset.dvd_prod_of_mem (fun β : F => (X - C β) ^ eexp W β) (Finset.mem_univ α)
      exact ⟨G₁ * m, by rw [hN', hG₁, hm]; ring⟩
    · have h2 : 2 - eexp W α = 0 := by omega
      rw [h2, pow_zero]
      exact isCoprime_one_right
  have e : ι (Nb W) / ι ((X ^ Fintype.card F - X) ^ 2) = ι N' / ι (Db W) := by
    rw [hN', ← hD, map_mul, map_mul, mul_div_mul_left _ _ ((map_ne_zero_iff _ hinj).mpr hG0)]
  rw [e, ht_div hcop hDb0]
  have d1 : (Gb W).natDegree + N'.natDegree = 2 * Fintype.card F + 1 := by
    rw [← natDegree_mul hG0 hN'0, ← hN', degN]
  have d2 : (Gb W).natDegree + (Db W).natDegree = 2 * Fintype.card F := by
    have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
    rw [← natDegree_mul hG0 hDb0, hD, natDegree_pow,
      natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow, natDegree_X]; exact hq1),
      natDegree_X_pow]
  have hmax : max N'.natDegree (Db W).natDegree = N'.natDegree := max_eq_left (by omega)
  rw [hmax]
  have hG := natDegree_Gb W
  have d1' : ((Gb W).natDegree : ℤ) + N'.natDegree = 2 * Fintype.card F + 1 := by
    exact_mod_cast d1
  linarith

omit [DecidableEq F] in
lemma Q_equation (hF : ringChar F ≠ 2) :
    (twist W).Equation (lam W * ι X ^ Fintype.card F)
      (lam W ^ 2 * lam W ^ (Fintype.card F / 2)) := by
  rw [twist_equation_iff']
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  have hk : lam W ^ (Fintype.card F / 2) * lam W ^ (Fintype.card F / 2) * lam W
      = lam W ^ Fintype.card F := by
    rw [← pow_add, ← pow_succ]
    congr 1
    omega
  have hp : lam W ^ Fintype.card F = (ι X ^ Fintype.card F) ^ 3
      + ι (C W.a₂) * (ι X ^ Fintype.card F) ^ 2 + ι (C W.a₄) * ι X ^ Fintype.card F
      + ι (C W.a₆) := by
    unfold lam
    rw [← map_pow, fW_pow_card]
    simp only [map_add, map_mul, map_pow]
  linear_combination (lam W ^ 3) * hk + (lam W ^ 3) * hp

variable [(twist W).IsElliptic]

/-- Точка Фробениуса `Q = (t^q, f(t)^{(q−1)/2})` в координатах Вейерштрасса. -/
noncomputable def Qpt (hF : ringChar F ≠ 2) : (twist W).Point :=
  .some (lam W * ι X ^ Fintype.card F) (lam W ^ 2 * lam W ^ (Fintype.card F / 2))
    (equation_iff_nonsingular.mp (Q_equation W hF))

omit [DecidableEq F] in
lemma ptHt_Q (hF : ringChar F ≠ 2) : ptHt W (Qpt W hF) = Fintype.card F := by
  show ht (lam W * ι X ^ Fintype.card F / lam W) = Fintype.card F
  rw [mul_div_cancel_left₀ _ (lam_ne_zero W), ← map_pow, ht_algebraMap, natDegree_X_pow]

lemma ptHt_Q_add_P0 [W.IsElliptic] (hF : ringChar F ≠ 2) (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) :
    (ptHt W (Qpt W hF + P0 W) : ℤ)
      = Fintype.card F + 1 - ∑ α : F, quadraticChar F (fcub W α) := by
  have hl := lam_ne_zero W
  have hinj := RatFunc.algebraMap_injective F
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hne : ι X ^ Fintype.card F - ι X ≠ 0 := by
    intro h
    have h' : (X ^ Fintype.card F - X : F[X]) = 0 := by
      apply hinj
      rw [map_sub, map_pow, h, map_zero]
    have hdeg : (X ^ Fintype.card F - X : F[X]).natDegree = Fintype.card F := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow, natDegree_X]; exact hq1),
        natDegree_X_pow]
    rw [h', natDegree_zero] at hdeg
    omega
  have hx : lam W * ι X ^ Fintype.card F ≠ lam W * ι X := by
    intro h
    exact hne (sub_eq_zero.mpr (mul_left_cancel₀ hl h))
  unfold Qpt P0
  rw [Point.add_of_X_ne hx]
  show (ht ((twist W).addX (lam W * ι X ^ Fintype.card F) (lam W * ι X)
      ((twist W).slope (lam W * ι X ^ Fintype.card F) (lam W * ι X)
        (lam W ^ 2 * lam W ^ (Fintype.card F / 2)) (lam W ^ 2)) / lam W) : ℤ) = _
  rw [slope_of_X_ne hx]
  have eN : ι (Nb W) = lam W * (lam W ^ (Fintype.card F / 2) - 1) ^ 2
      - (ι X ^ Fintype.card F - ι X) ^ 2 * (ι X ^ Fintype.card F + ι X + ι (C W.a₂)) := by
    simp only [Nb, lam, map_sub, map_mul, map_add, map_pow, map_one]
  have eD : ι ((X ^ Fintype.card F - X) ^ 2) = (ι X ^ Fintype.card F - ι X) ^ 2 := by
    simp only [map_sub, map_pow]
  have key : (twist W).addX (lam W * ι X ^ Fintype.card F) (lam W * ι X)
      ((lam W ^ 2 * lam W ^ (Fintype.card F / 2) - lam W ^ 2)
        / (lam W * ι X ^ Fintype.card F - lam W * ι X)) / lam W
      = ι (Nb W) / ι ((X ^ Fintype.card F - X) ^ 2) := by
    rw [eN, eD]
    simp only [addX, twist]
    have h1 : lam W * ι X ^ Fintype.card F - lam W * ι X
        = lam W * (ι X ^ Fintype.card F - ι X) := by ring
    rw [h1]
    field_simp
    ring
  rw [key]
  exact ht_base W hF ha1 ha3

/-- `d(n) = ht x(Q + n·P₀)`. -/
noncomputable def dseq (hF : ringChar F ≠ 2) (n : ℤ) : ℤ :=
  (ptHt W (Qpt W hF + n • P0 W) : ℤ)

omit [DecidableEq F] in
lemma dseq_step (hF : ringChar F ≠ 2) (hd : disc4 W.a₂ W.a₄ W.a₆ ≠ 0) (n : ℤ) :
    dseq W hF (n + 1) + dseq W hF (n - 1) = 2 * dseq W hF n + 2 := by
  have h := twist_step W (Ring.two_ne_zero hF) hd (Qpt W hF + n • P0 W)
  have e1 : Qpt W hF + (n + 1) • P0 W = Qpt W hF + n • P0 W + P0 W := by
    rw [add_zsmul, one_zsmul, add_assoc]
  have e2 : Qpt W hF + (n - 1) • P0 W = Qpt W hF + n • P0 W - P0 W := by
    rw [sub_zsmul, one_zsmul]
    abel
  unfold dseq
  rw [e1, e2]
  exact_mod_cast h

end Finite

/-! ## Квадратичная последовательность и вывод границы -/

section Quadratic

/-- Последовательность со вторыми разностями 2 — квадратный трёхчлен. -/
lemma quad_of_step (d : ℤ → ℤ) (h : ∀ n, d (n + 1) + d (n - 1) = 2 * d n + 2) (n : ℤ) :
    d n = n ^ 2 + (d 1 - d 0 - 1) * n + d 0 := by
  have key : ∀ n : ℤ, d n = n ^ 2 + (d 1 - d 0 - 1) * n + d 0
      ∧ d (n + 1) = (n + 1) ^ 2 + (d 1 - d 0 - 1) * (n + 1) + d 0 := by
    intro n
    induction n using Int.induction_on with
    | zero =>
      refine ⟨by ring, ?_⟩
      rw [zero_add]
      ring
    | succ i ih =>
      obtain ⟨ha, hb⟩ := ih
      refine ⟨hb, ?_⟩
      have h' := h (i + 1)
      rw [add_sub_cancel_right] at h'
      linear_combination h' + 2 * hb - ha
    | pred i ih =>
      obtain ⟨ha, hb⟩ := ih
      have h' := h (-i)
      refine ⟨?_, ?_⟩
      · linear_combination h' + 2 * ha - hb
      · rw [sub_add_cancel]
        exact ha
  exact (key n).1

/-- Если `n² − s·n + q ≥ 0` при всех целых `n` и `q` нечётно, то `s² ≤ 4q`. -/
lemma sq_le_of_quad_nonneg {s q : ℤ} (hq : q % 2 = 1) (h : ∀ n : ℤ, 0 ≤ n ^ 2 - s * n + q) :
    s ^ 2 ≤ 4 * q := by
  rcases Int.emod_two_eq_zero_or_one s with h0 | h1
  · obtain ⟨m, rfl⟩ : ∃ m, s = 2 * m := ⟨s / 2, by omega⟩
    have hn := h m
    have e : (2 * m) ^ 2 = 4 * q - 4 * (m ^ 2 - 2 * m * m + q) := by ring
    rw [e]
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m, s = 2 * m + 1 := ⟨s / 2, by omega⟩
    have hn := h m
    have e : m ^ 2 - (2 * m + 1) * m + q = q - m * (m + 1) := by ring
    rw [e] at hn
    obtain ⟨r, hr⟩ := Int.even_mul_succ_self m
    have hlt : m * (m + 1) < q := by
      rcases lt_or_eq_of_le (sub_nonneg.mp hn) with hlt | heq
      · exact hlt
      · omega
    have hsq : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    rw [hsq]
    linarith

end Quadratic

/-! ## Теорема Хассе -/

section Main

open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

attribute [local instance] instDecEqRatFunc

omit [Fintype F] [DecidableEq F] in
lemma Δ_eq_disc4 {W : WeierstrassCurve.Affine F} (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) :
    W.Δ = 4 * disc4 W.a₂ W.a₄ W.a₆ := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, disc4, ha1, ha3]
  ring

/-- **Теорема Хассе** в форме суммы характеров: `(Σₓ χ(f(x)))² ≤ 4q`. -/
theorem hasse_sum_sq {W : WeierstrassCurve.Affine F} [W.IsElliptic] (hF : ringChar F ≠ 2)
    (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) :
    (∑ x : F, quadraticChar F (fcub W x)) ^ 2 ≤ 4 * (Fintype.card F : ℤ) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hd : disc4 W.a₂ W.a₄ W.a₆ ≠ 0 := by
    intro h
    apply W.isUnit_Δ.ne_zero
    rw [Δ_eq_disc4 ha1 ha3, h, mul_zero]
  have : (twist W).IsElliptic := ⟨(twist_Δ_ne_zero W h2 hd).isUnit⟩
  have hstep := dseq_step W hF hd
  have hquad := quad_of_step (dseq W hF) hstep
  have d0 : dseq W hF 0 = Fintype.card F := by
    unfold dseq
    rw [zero_zsmul, add_zero, ptHt_Q]
  have d1 : dseq W hF 1 = Fintype.card F + 1 - ∑ α : F, quadraticChar F (fcub W α) := by
    unfold dseq
    rw [one_zsmul]
    exact ptHt_Q_add_P0 W hF ha1 ha3
  have hodd : (Fintype.card F : ℤ) % 2 = 1 := by
    have h := FiniteField.odd_card_of_char_ne_two hF
    omega
  refine sq_le_of_quad_nonneg hodd fun n => ?_
  have hn : 0 ≤ dseq W hF n := Int.natCast_nonneg _
  rw [hquad n, d0, d1] at hn
  linarith

/-- Граница Хассе верна для всех эллиптических кривых `y² = кубика` над конечным полем. -/
theorem hasseBound : HasseBound F := by
  intro W' ha1 ha3 hΔ
  by_cases hF : ringChar F = 2
  · exfalso
    apply hΔ
    have h2 : (2 : F) = 0 := by
      have h := ringChar.Nat.cast_ringChar (R := F)
      rw [hF] at h
      exact_mod_cast h
    rw [Δ_eq_disc4 ha1 ha3]
    have h4 : (4 : F) = 2 * 2 := by norm_num
    rw [h4, h2, zero_mul, zero_mul]
  · have : W'.IsElliptic := ⟨hΔ.isUnit⟩
    exact hasse_sum_sq hF ha1 ha3

end Main


end Manin

/-! ## Следствия -/

section Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {W : WeierstrassCurve.Affine F} [W.IsElliptic]

/-- **Теорема Хассе.** Для эллиптической кривой `y² = x³ + a₂x² + a₄x + a₆` над конечным полем
нечётной характеристики `(#E(F) − (q + 1))² ≤ 4q`, то есть `|#E(F) − (q + 1)| ≤ 2√q`. -/
theorem hasse (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (hF : ringChar F ≠ 2) :
    ((Fintype.card W.Point : ℤ) - (Fintype.card F + 1)) ^ 2 ≤ 4 * (Fintype.card F : ℤ) := by
  rw [card_point_eq ha1 ha3 hF]
  have e : (Fintype.card F : ℤ) + 1 + ∑ x : F, quadraticChar F (fcub W x) - (Fintype.card F + 1)
      = ∑ x : F, quadraticChar F (fcub W x) := by ring
  rw [e]
  exact Manin.hasse_sum_sq hF ha1 ha3

/-- **Боковые лепестки, безусловно.** Если у `f` нет корней в `F`, то для любой точки
`T = (t, y_T)` автокорреляция знаков удовлетворяет `A(T)² ≤ 4q`, то есть `|A(T)| ≤ 2√q`. -/
theorem autocorr_sq_le_four_card (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (hF : ringChar F ≠ 2)
    (hnoroot : ∀ x, fcub W x ≠ 0) {t yT : F} (hT : W.Nonsingular t yT) :
    autocorr W (.some t yT hT) ^ 2 ≤ 4 * (Fintype.card F : ℤ) :=
  autocorr_sq_le Manin.hasseBound ha1 ha3 hF hnoroot hT

end Corollaries

end EllipticLegendre
