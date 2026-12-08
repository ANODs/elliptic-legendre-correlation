/-
# Граница Хассе и боковые лепестки автокорреляции

Обозначения как в `EllipticLegendre.lean`: `E : y² = f(x)`, `f(x) = x³ + a₂x² + a₄x + a₆`,
над конечным полем `F` нечётной характеристики, `q = #F`, `χ` — квадратичный характер,
`A(T) = Σ_U ε(U)·ε(U+T)`.

Доказано (без `sorry`):

* `card_point_eq`: `#E(F) = q + 1 + Σₓ χ(f(x))`;
* `apInf_eq_model`: кривая рода 1 `E_{∞,t}: w² = (x − t)·f(x)` при `f(t) ≠ 0` имеет явную
  модель Вейерштрасса `infModel`:
  `y² = v³ + f′(t)·v² + (3t + a₂)·f(t)·v + f(t)²`, и
  `a(E_{∞,t}) = −Σ_v χ(v³ + f′(t)v² + (3t + a₂)f(t)v + f(t)²)`;
  дискриминант модели равен `f(t)²·Δ(E)` (`infModel_Δ`);
* `autocorr_sq_le` (условно): если для всех эллиптических кривых `y² = кубика` над `F` верна
  граница Хассе (`HasseBound F`), то при отсутствии корней у `f` для любой `T ≠ O`
  `A(T)² ≤ 4q`, то есть `|A(T)| ≤ 2√q`;
* `sum_cube_char_sq_le` (безусловно): `(Σₓ χ(x³ + b))² ≤ 4q` при `b ≠ 0` — граница Хассе
  для кривых `y² = x³ + b` (j-инвариант 0), через суммы Якоби;
* `hasse_j0`: `(#E(F) − (q + 1))² ≤ 4q` для `E : y² = x³ + b`.

Гипотеза `HasseBound F` доказана в `EllipticManin.lean` (элементарное доказательство Манина),
там же безусловная версия `autocorr_sq_le_four_card`. Случай `j = 0` здесь доказан отдельно и
независимо, через суммы Якоби; сам он условие не снимает, так как модель `infModel` при общем `t`
не имеет комплексного умножения.
-/
import EllipticLegendre

open WeierstrassCurve WeierstrassCurve.Affine

namespace EllipticLegendre

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ## Число точек -/

section Count

variable {W : WeierstrassCurve.Affine F} [W.IsElliptic]

/-- `#E(F) = q + 1 + Σₓ χ(f(x))`. -/
theorem card_point_eq (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (hF : ringChar F ≠ 2) :
    (Fintype.card W.Point : ℤ) =
      Fintype.card F + 1 + ∑ x : F, quadraticChar F (fcub W x) := by
  have h := sum_points_x ha1 ha3 hF (fun _ : W.Point => (1 : ℤ)) (fun _ => 1) (fun _ _ _ => rfl)
  have hc : (Fintype.card W.Point : ℤ) = ∑ _P : W.Point, (1 : ℤ) := by simp
  rw [hc, h]
  simp only [one_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  ring

end Count

/-! ## Модель Вейерштрасса кривой `E_{∞,t}` -/

section Model

variable {W : WeierstrassCurve.Affine F}

variable (W) in
/-- Модель Вейерштрасса кривой `w² = (x − t)·f(x)`: подстановка `x = t + f(t)/v`. -/
def infModel (t : F) : WeierstrassCurve.Affine F :=
  ({ a₁ := 0, a₂ := fder W t, a₃ := 0, a₄ := (3 * t + W.a₂) * fcub W t, a₆ := fcub W t ^ 2 } :
    WeierstrassCurve F)

omit [Fintype F] [DecidableEq F] in
/-- Дискриминант модели: `Δ(infModel) = f(t)²·Δ(E)`. -/
lemma infModel_Δ (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) (t : F) :
    (infModel W t).Δ = fcub W t ^ 2 * W.Δ := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, infModel, fcub, fder, ha1, ha3]
  ring

omit [Fintype F] [DecidableEq F] in
/-- Кубика модели в точке `v = f(t)/(x − t)` отличается от `(x − t)·f(x)` на квадрат. -/
lemma fcub_infModel (t : F) {x : F} (hx : x ≠ t) :
    fcub (infModel W t) (fcub W t / (x - t)) =
      (fcub W t / (x - t) ^ 2) ^ 2 * ((x - t) * fcub W x) := by
  have h : x - t ≠ 0 := sub_ne_zero.mpr hx
  simp only [fcub, infModel, fder]
  field_simp
  ring

/-- След Фробениуса `E_{∞,t}` через модель Вейерштрасса: `a(E_{∞,t}) = −Σ_v χ(h(v))`. -/
theorem apInf_eq_model {t : F} (ht : fcub W t ≠ 0) :
    apInf W t = -∑ v : F, quadraticChar F (fcub (infModel W t) v) := by
  classical
  have h0 : fcub (infModel W t) 0 = fcub W t ^ 2 := by simp [fcub, infModel]
  have hbij : ∑ x ∈ Finset.univ.erase t, quadraticChar F ((x - t) * fcub W x)
      = ∑ v ∈ Finset.univ.erase (0 : F), quadraticChar F (fcub (infModel W t) v) := by
    refine Finset.sum_nbij' (fun x => fcub W t / (x - t)) (fun v => t + fcub W t / v)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have hx' : x - t ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hx)
      exact Finset.mem_erase.mpr ⟨div_ne_zero ht hx', Finset.mem_univ _⟩
    · intro v hv
      have hv' : v ≠ 0 := Finset.ne_of_mem_erase hv
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h
      have h' : fcub W t / v = 0 := by linear_combination h
      exact div_ne_zero ht hv' h'
    · intro x hx
      have hx' : x - t ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hx)
      show t + fcub W t / (fcub W t / (x - t)) = x
      rw [div_div_cancel₀ ht]
      ring
    · intro v hv
      have hv' : v ≠ 0 := Finset.ne_of_mem_erase hv
      show fcub W t / (t + fcub W t / v - t) = v
      rw [add_sub_cancel_left, div_div_cancel₀ ht]
    · intro x hx
      have hxt : x ≠ t := Finset.ne_of_mem_erase hx
      have hx' : x - t ≠ 0 := sub_ne_zero.mpr hxt
      show quadraticChar F ((x - t) * fcub W x)
        = quadraticChar F (fcub (infModel W t) (fcub W t / (x - t)))
      rw [fcub_infModel t hxt, map_mul (quadraticChar F) ((fcub W t / (x - t) ^ 2) ^ 2),
        quadraticChar_sq_one' (div_ne_zero ht (pow_ne_zero 2 hx')), one_mul]
  have hL : ∑ x : F, quadraticChar F ((x - t) * fcub W x)
      = ∑ x ∈ Finset.univ.erase t, quadraticChar F ((x - t) * fcub W x) :=
    (Finset.sum_erase _ (by simp)).symm
  have hR : ∑ v : F, quadraticChar F (fcub (infModel W t) v)
      = 1 + ∑ v ∈ Finset.univ.erase (0 : F), quadraticChar F (fcub (infModel W t) v) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F)), h0,
      quadraticChar_sq_one' ht]
  unfold apInf
  rw [hL, hR, hbij]
  ring

end Model

/-! ## Условная граница боковых лепестков -/

section Conditional

variable (F) in
/-- Граница Хассе для всех эллиптических кривых `y² = x³ + a₂x² + a₄x + a₆` над `F`:
`(Σₓ χ(f(x)))² ≤ 4q`, то есть `|#E(F) − (q + 1)| ≤ 2√q`. -/
def HasseBound : Prop :=
  ∀ W' : WeierstrassCurve.Affine F, W'.a₁ = 0 → W'.a₃ = 0 → W'.Δ ≠ 0 →
    (∑ x : F, quadraticChar F (fcub W' x)) ^ 2 ≤ 4 * (Fintype.card F : ℤ)

variable {W : WeierstrassCurve.Affine F} [W.IsElliptic]

/-- Из границы Хассе: `a(E_{∞,t})² ≤ 4q` при `f(t) ≠ 0`. -/
theorem apInf_sq_le (hH : HasseBound F) (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) {t : F}
    (ht : fcub W t ≠ 0) : apInf W t ^ 2 ≤ 4 * (Fintype.card F : ℤ) := by
  rw [apInf_eq_model ht, neg_sq]
  refine hH (infModel W t) rfl rfl ?_
  rw [infModel_Δ ha1 ha3]
  exact mul_ne_zero (pow_ne_zero 2 ht) W.isUnit_Δ.ne_zero

/-- **Боковые лепестки.** Если верна граница Хассе и у `f` нет корней в `F`, то для любой
точки `T = (t, y_T)` автокорреляция удовлетворяет `A(T)² ≤ 4q`. -/
theorem autocorr_sq_le (hH : HasseBound F) (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0)
    (hF : ringChar F ≠ 2) (hnoroot : ∀ x, fcub W x ≠ 0) {t yT : F} (hT : W.Nonsingular t yT) :
    autocorr W (.some t yT hT) ^ 2 ≤ 4 * (Fintype.card F : ℤ) := by
  rw [autocorrelation_odd ha1 ha3 hF hnoroot hT]
  have h : (-quadraticChar F (-1) * apInf W t) ^ 2
      = quadraticChar F (-1) * quadraticChar F (-1) * apInf W t ^ 2 := by ring
  rw [h, chi_neg_one_sq, one_mul]
  exact apInf_sq_le hH ha1 ha3 (hnoroot t)

end Conditional

/-! ## Граница Хассе для `y² = x³ + b` через суммы Якоби -/

section JZero

omit [DecidableEq F] in
/-- Значения мультипликативного характера по модулю не больше 1. -/
lemma mulChar_norm_le_one (φ : MulChar F ℂ) (a : F) : ‖φ a‖ ≤ 1 := by
  by_cases ha : a = 0
  · rw [ha, MulChar.map_zero φ, norm_zero]
    exact zero_le_one
  · have h1 : φ a ^ (Fintype.card F - 1) = 1 := by
      rw [← map_pow, FiniteField.pow_card_sub_one_eq_one a ha, map_one]
    have hq : Fintype.card F - 1 ≠ 0 := by
      have := Fintype.one_lt_card (α := F)
      omega
    exact (Complex.norm_eq_one_of_pow_eq_one h1 hq).le

omit [DecidableEq F] in
/-- `|J(χ, φ)|² = q` для нетривиальных `χ`, `φ`, `χφ`. -/
lemma jacobiSum_norm_sq {χ φ : MulChar F ℂ} (hχ : χ ≠ 1) (hφ : φ ≠ 1) (hχφ : χ * φ ≠ 1) :
    ‖jacobiSum χ φ‖ ^ 2 = Fintype.card F := by
  have hchar : ringChar ℂ ≠ ringChar F := by
    rw [ringChar.eq_zero]
    exact (CharP.ringChar_ne_zero_of_finite F).symm
  have h := jacobiSum_mul_jacobiSum_inv hchar hχ hφ hχφ
  have hstar : jacobiSum χ⁻¹ φ⁻¹ = (starRingEnd ℂ) (jacobiSum χ φ) := by
    simp only [jacobiSum, map_sum, map_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← MulChar.star_apply', ← MulChar.star_apply']
    rfl
  rw [hstar, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

omit [DecidableEq F] in
/-- Сдвинутая сумма двух характеров сводится к сумме Якоби. -/
lemma sum_mulChar_shift (φ χ : MulChar F ℂ) {b : F} (hb : b ≠ 0) :
    ∑ u : F, φ u * χ (u + b) = φ (-b) * χ b * jacobiSum φ χ := by
  rw [jacobiSum, Finset.mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft₀ (-b) (neg_ne_zero.mpr hb)) _ _ fun v => ?_
  show φ (-b) * χ b * (φ v * χ (1 - v)) = φ (-b * v) * χ (-b * v + b)
  rw [show -b * v + b = b * (1 - v) by ring, map_mul, map_mul]
  ring

/-- Сумма по `x` функции от `x³` — сумма по `u` с кратностью `#{x : x³ = u}`. -/
lemma sum_comp_cube (g : F → ℂ) :
    ∑ x : F, g (x ^ 3)
      = ∑ u : F, ((Finset.univ.filter (fun x : F => x ^ 3 = u)).card : ℂ) * g u := by
  have h : ∀ u : F, ((Finset.univ.filter (fun x : F => x ^ 3 = u)).card : ℂ) * g u
      = ∑ x : F, if x ^ 3 = u then g u else 0 := by
    intro u
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- Число кубических корней через кубический характер: `#{x : x³ = u} = 1 + χ₃(u) + χ₃(u)²`. -/
lemma card_cube_roots {χ₃ : MulChar F ℂ} (h1 : χ₃ ≠ 1) (h3 : χ₃ ^ 3 = 1) (u : F) :
    ((Finset.univ.filter (fun x : F => x ^ 3 = u)).card : ℂ) = 1 + χ₃ u + χ₃ u ^ 2 := by
  classical
  -- значения на ненулевых элементах — кубические корни из единицы
  have hcube : ∀ a : F, a ≠ 0 → χ₃ a ^ 3 = 1 := by
    intro a ha
    rw [← MulChar.pow_apply' χ₃ (by norm_num), h3]
    exact MulChar.one_apply (isUnit_iff_ne_zero.mpr ha)
  have hsq : χ₃ ^ 2 ≠ 1 := by
    intro h
    apply h1
    have h' : χ₃ ^ 3 = χ₃ ^ 2 * χ₃ := pow_succ χ₃ 2
    rw [h, one_mul] at h'
    rw [← h', h3]
  let N : F → ℕ := fun u => (Finset.univ.filter (fun x : F => x ^ 3 = u)).card
  let T : F → ℕ := fun u => if χ₃ u = 1 then 3 else 0
  have hT : ∀ a : F, a ≠ 0 → (T a : ℂ) = 1 + χ₃ a + χ₃ a ^ 2 := by
    intro a ha
    by_cases hz : χ₃ a = 1
    · simp only [T, ite_eq_left hz]
      rw [hz]
      norm_num
    · simp only [T, ite_eq_right hz]
      have hfac : (χ₃ a - 1) * (1 + χ₃ a + χ₃ a ^ 2) = 0 := by
        linear_combination hcube a ha
      rcases mul_eq_zero.mp hfac with h | h
      · exact absurd (sub_eq_zero.mp h) hz
      · rw [h]
        simp
  have hN3 : ∀ a : F, N a ≤ 3 := by
    intro a
    calc N a ≤ (Polynomial.nthRoots 3 a).toFinset.card :=
          Finset.card_le_card fun x hx => by
            rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by norm_num)]
            exact (Finset.mem_filter.mp hx).2
      _ ≤ Multiset.card (Polynomial.nthRoots 3 a) := Multiset.toFinset_card_le _
      _ ≤ 3 := Polynomial.card_nthRoots 3 a
  have hle : ∀ a ∈ Finset.univ.erase (0 : F), N a ≤ T a := by
    intro a ha
    have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
    by_cases hN : N a = 0
    · rw [hN]
      exact Nat.zero_le _
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hN)
      have hxa : x ^ 3 = a := (Finset.mem_filter.mp hx).2
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact ha0 (by rw [← hxa]; simp)
      have hz : χ₃ a = 1 := by rw [← hxa, map_pow, hcube x hx0]
      simp only [T, ite_eq_left hz]
      exact hN3 a
  have hN0 : N 0 = 1 := by
    have : Finset.univ.filter (fun x : F => x ^ 3 = 0) = {0} := by
      ext x
      simp
    simp only [N, this, Finset.card_singleton]
  have hsumN : N 0 + ∑ a ∈ Finset.univ.erase (0 : F), N a = Fintype.card F := by
    rw [Finset.add_sum_erase Finset.univ N (Finset.mem_univ 0)]
    exact (Finset.card_eq_sum_card_fiberwise (f := fun x : F => x ^ 3) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  have hsumT : 1 + ∑ a ∈ Finset.univ.erase (0 : F), T a = Fintype.card F := by
    have hC : ((1 + ∑ a ∈ Finset.univ.erase (0 : F), T a : ℕ) : ℂ) = (Fintype.card F : ℂ) := by
      push_cast
      rw [Finset.sum_congr rfl (fun a ha => hT a (Finset.ne_of_mem_erase ha))]
      have hfull : ∑ a : F, ((1 : ℂ) + χ₃ a + χ₃ a ^ 2) = (Fintype.card F : ℂ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          MulChar.sum_eq_zero_of_ne_one h1]
        have h2 : ∑ a : F, χ₃ a ^ 2 = 0 := by
          rw [← MulChar.sum_eq_zero_of_ne_one hsq]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [MulChar.pow_apply' χ₃ (by norm_num)]
        rw [h2]
        simp
      rw [← hfull, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F)),
        MulChar.map_zero χ₃]
      ring
    exact_mod_cast hC
  have hsum : ∑ a ∈ Finset.univ.erase (0 : F), N a = ∑ a ∈ Finset.univ.erase (0 : F), T a := by
    rw [hN0] at hsumN
    omega
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
  by_cases hu : u = 0
  · subst hu
    show ((N 0 : ℕ) : ℂ) = _
    rw [hN0, MulChar.map_zero χ₃]
    simp
  · have h := heq u (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩)
    show ((N u : ℕ) : ℂ) = _
    rw [h, hT u hu]

/-- **Граница Хассе для `j = 0`.** `(Σₓ χ(x³ + b))² ≤ 4q` при `b ≠ 0`. -/
theorem sum_cube_char_sq_le (hF : ringChar F ≠ 2) {b : F} (hb : b ≠ 0) :
    (∑ x : F, quadraticChar F (x ^ 3 + b)) ^ 2 ≤ 4 * (Fintype.card F : ℤ) := by
  by_cases h3 : 3 ∣ Fintype.card F - 1
  · -- q ≡ 1 (mod 3): сумма раскладывается в две суммы Якоби модуля √q
    obtain ⟨χ₃, hord⟩ :=
      MulChar.exists_mulChar_orderOf F h3 (Complex.isPrimitiveRoot_exp 3 (by norm_num))
    have hχ₃1 : χ₃ ≠ 1 := by
      intro h
      rw [h, orderOf_one] at hord
      norm_num at hord
    have hχ₃3 : χ₃ ^ 3 = 1 := by
      rw [← hord]
      exact pow_orderOf_eq_one χ₃
    have hχ₃sq : χ₃ ^ 2 ≠ 1 := by
      intro h
      apply hχ₃1
      have h' : χ₃ ^ 3 = χ₃ ^ 2 * χ₃ := pow_succ χ₃ 2
      rw [h, one_mul] at h'
      rw [← h', hχ₃3]
    set χ₂ : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ) with hχ₂
    have hχ₂1 : χ₂ ≠ 1 :=
      (MulChar.ringHomComp_ne_one_iff (Int.cast_injective)).mpr (quadraticChar_ne_one hF)
    have hχ₂sq : χ₂ ^ 2 = 1 :=
      ((quadraticChar_isQuadratic F).comp (Int.castRingHom ℂ)).sq_eq_one
    have h31 : χ₃ * χ₂ ≠ 1 := by
      intro h
      apply hχ₃sq
      have h' : (χ₃ * χ₂) ^ 2 = χ₃ ^ 2 * χ₂ ^ 2 := mul_pow _ _ _
      rw [h, hχ₂sq, one_pow, mul_one] at h'
      exact h'.symm
    have h32 : χ₃ ^ 2 * χ₂ ≠ 1 := by
      intro h
      apply hχ₃1
      have h' : (χ₃ ^ 2 * χ₂) ^ 2 = χ₃ ^ 3 * χ₃ * χ₂ ^ 2 := by
        rw [mul_pow]
        congr 1
        rw [← pow_mul, ← pow_succ]
      rw [h, hχ₂sq, hχ₃3, one_pow, one_mul, mul_one] at h'
      exact h'.symm
    set S : ℤ := ∑ x : F, quadraticChar F (x ^ 3 + b) with hS
    have key : (S : ℂ) = χ₃ (-b) * χ₂ b * jacobiSum χ₃ χ₂
        + (χ₃ ^ 2) (-b) * χ₂ b * jacobiSum (χ₃ ^ 2) χ₂ := by
      rw [hS]
      push_cast
      have e1 : ∀ x : F, ((quadraticChar F (x ^ 3 + b) : ℤ) : ℂ) = χ₂ (x ^ 3 + b) := fun _ => rfl
      simp_rw [e1]
      rw [sum_comp_cube (fun u => χ₂ (u + b))]
      simp_rw [card_cube_roots hχ₃1 hχ₃3, add_mul, one_mul]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have s0 : ∑ u : F, χ₂ (u + b) = 0 := by
        rw [show (∑ u : F, χ₂ (u + b)) = ∑ u : F, χ₂ u from
          Equiv.sum_comp (Equiv.addRight b) (fun u => χ₂ u)]
        exact MulChar.sum_eq_zero_of_ne_one hχ₂1
      rw [s0, zero_add, sum_mulChar_shift χ₃ χ₂ hb, ← sum_mulChar_shift (χ₃ ^ 2) χ₂ hb]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [MulChar.pow_apply' χ₃ (by norm_num)]
    have n1 := jacobiSum_norm_sq hχ₃1 hχ₂1 h31
    have n2 := jacobiSum_norm_sq hχ₃sq hχ₂1 h32
    have hnorm : ‖(S : ℂ)‖ ≤ ‖jacobiSum χ₃ χ₂‖ + ‖jacobiSum (χ₃ ^ 2) χ₂‖ := by
      rw [key]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul]
        calc ‖χ₃ (-b)‖ * ‖χ₂ b‖ * ‖jacobiSum χ₃ χ₂‖
            ≤ 1 * 1 * ‖jacobiSum χ₃ χ₂‖ := by
              gcongr <;> exact mulChar_norm_le_one _ _
          _ = ‖jacobiSum χ₃ χ₂‖ := by ring
      · rw [norm_mul, norm_mul]
        calc ‖(χ₃ ^ 2) (-b)‖ * ‖χ₂ b‖ * ‖jacobiSum (χ₃ ^ 2) χ₂‖
            ≤ 1 * 1 * ‖jacobiSum (χ₃ ^ 2) χ₂‖ := by
              gcongr <;> exact mulChar_norm_le_one _ _
          _ = ‖jacobiSum (χ₃ ^ 2) χ₂‖ := by ring
    have hreal : ((S : ℤ) : ℝ) ^ 2 ≤ 4 * (Fintype.card F : ℝ) := by
      have habs : ‖(S : ℂ)‖ = |(S : ℝ)| := Complex.norm_intCast S
      have hS2 : ((S : ℤ) : ℝ) ^ 2 = ‖(S : ℂ)‖ ^ 2 := by rw [habs, sq_abs]
      rw [hS2]
      have hm := mul_self_le_mul_self (norm_nonneg (S : ℂ)) hnorm
      nlinarith [sq_nonneg (‖jacobiSum χ₃ χ₂‖ - ‖jacobiSum (χ₃ ^ 2) χ₂‖)]
    exact_mod_cast hreal
  · -- 3 ∤ q − 1: возведение в куб — биекция, сумма равна нулю
    have hinj : Function.Injective (fun x : F => x ^ 3) := by
      intro x y hxy
      simp only at hxy
      by_cases hy : y = 0
      · rw [hy, zero_pow (by norm_num)] at hxy
        rw [hy]
        exact (pow_eq_zero_iff (by norm_num)).mp hxy
      · have hx : x ≠ 0 := by
          intro hx
          rw [hx, zero_pow (by norm_num)] at hxy
          exact hy ((pow_eq_zero_iff (by norm_num)).mp hxy.symm)
        have hz : (x / y) ^ 3 = 1 := by
          rw [div_pow, hxy, div_self (pow_ne_zero 3 hy)]
        have hzq : (x / y) ^ (Fintype.card F - 1) = 1 :=
          FiniteField.pow_card_sub_one_eq_one _ (div_ne_zero hx hy)
        have hord : orderOf (x / y) ∣ Nat.gcd 3 (Fintype.card F - 1) :=
          Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hz) (orderOf_dvd_of_pow_eq_one hzq)
        have hg : Nat.gcd 3 (Fintype.card F - 1) = 1 :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3
        rw [hg, Nat.dvd_one, orderOf_eq_one_iff] at hord
        exact (div_eq_one_iff_eq hy).mp hord
    have hsum : ∑ x : F, quadraticChar F (x ^ 3 + b) = ∑ u : F, quadraticChar F (u + b) :=
      Fintype.sum_equiv (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)) _ _
        (fun _ => rfl)
    rw [hsum, show (∑ u : F, quadraticChar F (u + b)) = ∑ u : F, quadraticChar F u from
      Equiv.sum_comp (Equiv.addRight b) (fun u => quadraticChar F u), quadraticChar_sum_zero hF]
    positivity

/-- **Теорема Хассе для кривых `y² = x³ + b`.** `(#E(F) − (q + 1))² ≤ 4q`. -/
theorem hasse_j0 {W : WeierstrassCurve.Affine F} [W.IsElliptic] (ha1 : W.a₁ = 0)
    (ha2 : W.a₂ = 0) (ha3 : W.a₃ = 0) (ha4 : W.a₄ = 0) (hF : ringChar F ≠ 2) :
    ((Fintype.card W.Point : ℤ) - (Fintype.card F + 1)) ^ 2 ≤ 4 * (Fintype.card F : ℤ) := by
  have hb : W.a₆ ≠ 0 := by
    intro h
    apply W.isUnit_Δ.ne_zero
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, ha1, ha2, ha3, ha4, h]
  rw [card_point_eq ha1 ha3 hF]
  have hf : ∀ x : F, fcub W x = x ^ 3 + W.a₆ := by
    intro x
    simp [fcub, ha2, ha4]
  simp_rw [hf]
  have h := sum_cube_char_sq_le hF hb
  linarith [h]

end JZero

end EllipticLegendre
