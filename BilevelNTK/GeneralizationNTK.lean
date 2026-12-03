/-
# Propositions E.22, E.25, D.4 and D.5: generalization of the trained network

The steps of the three generalization propositions. They are assembled into single statements in
`EndToEnd.lean`. The packing bound [89, Prop. 4.2.10] and the bounds of [58] are hypotheses.

* `deltaStar_pos`, `deltaStar_lt_one`, `deltaStar_lower`: the minimizer `δ⋆` of Lemma I.1 lies in
  `(0, 1)` when `x^{α+γ} > 4C₁(ln 6)³/C₂`, with a lower bound when `z ≥ e`.
* `expectation_split'`, `prop_E25_decomp`: the decomposition (63)–(66) of Proposition E.25.
* `prob_compl_inter4`, `m_cond_gauss`, `m_cond_poly`: the bound `P(Eᶜ) ≤ 4δ` and its width
  conditions.
* `E25_absorb`: Equation (67).
* `covering_card_le`, `log_LPsi_le`, `log_N_le`, `log_6N_le`, `add_pow_four_le`,
  `net_union_bound`, `prop_D4_sup_on_good`: the steps of Proposition D.4.

Main results
* `prop_E22_bound`, `prop_E22_prob`: Proposition E.22.
* `prop_E25_rate`: the rate of Proposition E.25 at `δ⋆` (Lemmas I.1, I.3 and I.8).
* `prop_D4_rate`: the rate of Proposition D.4 at `δ⋆`.
* `prop_D5`: Proposition D.5 (Proposition E.25 for the outer data).
* `prop_3_1`: Proposition 3.1.
-/
import BilevelNTK.SpectralRates
import BilevelNTK.Rates

open MeasureTheory Set Real

noncomputable section

namespace BilevelNTK

/-! ## Lemma I.1: `δ⋆ ∈ (0, 1)` and a lower bound on `δ⋆` -/

section deltaStar

variable {C₁ C₂ α γ x : ℝ}

theorem lambertW_pos {z : ℝ} (hz : 0 < z) : 0 < lambertW z := by
  rcases (lambertW_nonneg z).lt_or_eq with h | h
  · exact h
  · have := lambertW_mul_exp hz.le
    rw [← h, zero_mul] at this; linarith

theorem deltaStar_pos (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hx : 0 < x) :
    0 < deltaStar C₁ C₂ α γ x := by
  unfold deltaStar
  have := lambertW_pos (zI1_pos (α := α) (γ := γ) hC₁ hC₂ hx)
  positivity

/-- **Lemma I.1** (`δ⋆ < 1`): if `x^{α+γ} > 4C₁(ln 6)³/C₂` then `δ⋆ < 1`. -/
theorem deltaStar_lt_one (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hx : 0 < x)
    (hcond : 4 * C₁ * log 6 ^ 3 / C₂ < x ^ (α + γ)) : deltaStar C₁ C₂ α γ x < 1 := by
  set z := zI1 C₁ C₂ α γ x
  have hz : 0 < z := zI1_pos hC₁ hC₂ hx
  set W := lambertW z
  set w₀ := log 6 / 3
  have hw₀ : 0 < w₀ := by have := log_pos (by norm_num : (1 : ℝ) < 6); positivity
  -- `z > w₀ e^{w₀}`
  have hcube : (w₀ * exp w₀) ^ 3 = 6 * w₀ ^ 3 := by
    have : exp w₀ ^ 3 = 6 := by
      rw [show exp w₀ ^ 3 = exp (w₀ + w₀ + w₀) by rw [exp_add, exp_add]; ring]
      rw [show w₀ + w₀ + w₀ = log 6 by simp only [w₀]; ring, exp_log (by norm_num)]
    rw [mul_pow, this]; ring
  have hz3 : z ^ 3 = C₂ / (18 * C₁) * x ^ (α + γ) := zI1_cube hC₁ hC₂ hx
  have hlt3 : (w₀ * exp w₀) ^ 3 < z ^ 3 := by
    rw [hcube, hz3]
    have h1 : 6 * w₀ ^ 3 = C₂ / (18 * C₁) * (4 * C₁ * log 6 ^ 3 / C₂) := by
      simp only [w₀]; field_simp; ring
    rw [h1]
    exact mul_lt_mul_of_pos_left hcond (by positivity)
  have hlt : w₀ * exp w₀ < z := lt_of_pow_lt_pow_left₀ 3 hz.le hlt3
  have hW : w₀ < W := by
    by_contra h
    push_neg at h
    have hWz := lambertW_mul_exp hz.le
    have : W * exp W ≤ w₀ * exp w₀ :=
      mul_exp_strictMonoOn.monotoneOn (lambertW_nonneg z) hw₀.le h
    linarith
  have hlog := lemma_I1_log (α := α) (γ := γ) hC₁ hC₂ hx
  have hd := deltaStar_pos (α := α) (γ := γ) hC₁ hC₂ hx
  have h6 : log 6 < log (6 / deltaStar C₁ C₂ α γ x) := by
    rw [hlog]; simp only [w₀] at hW; linarith
  have := (log_lt_log_iff (by norm_num) (by positivity)).1 h6
  rw [lt_div_iff₀ hd] at this
  linarith

/-- If `z ≥ e` then `W₀(z) ≥ 1`, hence `δ⋆ ≥ (108C₁/C₂) x^{-(α+γ)}`. -/
theorem deltaStar_lower (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hx : 0 < x)
    (hz : exp 1 ≤ zI1 C₁ C₂ α γ x) :
    108 * C₁ / C₂ * x ^ (-(α + γ)) ≤ deltaStar C₁ C₂ α γ x := by
  set z := zI1 C₁ C₂ α γ x
  have hz0 : 0 < z := zI1_pos hC₁ hC₂ hx
  have hW : 1 ≤ lambertW z := by
    by_contra h
    push_neg at h
    have hWz := lambertW_mul_exp hz0.le
    have : lambertW z * exp (lambertW z) < 1 * exp 1 :=
      mul_exp_strictMonoOn (lambertW_nonneg z) (by simp : (1 : ℝ) ∈ Ici 0) h
    linarith
  unfold deltaStar
  have : 1 ≤ lambertW z ^ 3 := one_le_pow₀ hW
  have hpos : 0 ≤ 108 * C₁ / C₂ * x ^ (-(α + γ)) := by positivity
  nlinarith

end deltaStar

/-! ## Proposition E.22 -/

theorem one_lt_log_six_div {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : 1 < log (6 / δ) := by
  have h6 : 6 < 6 / δ := by rw [lt_div_iff₀ hδ0]; linarith
  have : exp 1 < 6 / δ := lt_of_le_of_lt (exp_one_le_three.trans (by norm_num)) h6
  rw [lt_log_iff_exp_lt (by positivity)]; exact this

/-- **Proposition E.22, deterministic part**: on the intersection of the two good events,
`‖f^{NN} - f⋆‖ ≤ (6C₂ + C₁) ln²(6/δ) n^{-r}` as soon as `m ≥ n^{24} (ln n)^{12}`
(Lemma I.8 gives `m^{-1/24}√(ln m) ≤ 6/n`), with `r = ½ s(p+1)/(s(p+1)+p) ≤ 1`. -/
theorem prop_E22_bound {eNN eNTK dsup C₁ C₂ m n δ r : ℝ} (hn : 3 ≤ n) (hr1 : r ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (_hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hm : n ^ (24 : ℝ) * log n ^ ((24 : ℝ) * (1 / 2)) ≤ m)
    (htri : eNN ≤ dsup + eNTK) (hd : dsup ≤ C₂ * m ^ (-(1 / 24 : ℝ)) * sqrt (log m))
    (hNTK : eNTK ≤ C₁ * log (6 / δ) ^ 2 * n ^ (-r)) :
    eNN ≤ (6 * C₂ + C₁) * log (6 / δ) ^ 2 * n ^ (-r) := by
  have hn0 : 0 < n := by linarith
  have hI8 := lemma_I8 (a := 24) (b := 1 / 2) hn (by norm_num) (by norm_num) (by norm_num) hm
  have h6 : (24 : ℝ) ^ (1 / 2 : ℝ) * (1 + 1 / 2) ^ (1 / 2 : ℝ) = 6 := by
    rw [← mul_rpow (by norm_num) (by norm_num), show (24 : ℝ) * (1 + 1 / 2) = 6 ^ (2 : ℝ) by norm_num,
      ← rpow_mul (by norm_num)]
    norm_num
  rw [h6, show (1 / 24 : ℝ) = 1 / 24 from rfl] at hI8
  have hsq : sqrt (log m) = log m ^ (1 / 2 : ℝ) := sqrt_eq_rpow _
  have hninv : n⁻¹ ≤ n ^ (-r) := by
    rw [← rpow_neg_one]; exact rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hL : 1 ≤ log (6 / δ) ^ 2 := one_le_pow₀ (one_lt_log_six_div hδ0 hδ1).le
  have hnr : 0 ≤ n ^ (-r) := by positivity
  have hd' : dsup ≤ 6 * C₂ * n ^ (-r) := by
    calc dsup ≤ C₂ * (m ^ (-(1 / 24 : ℝ)) * log m ^ (1 / 2 : ℝ)) := by rw [← hsq]; linarith
      _ ≤ C₂ * (6 * n⁻¹) := mul_le_mul_of_nonneg_left hI8 hC₂
      _ ≤ C₂ * (6 * n ^ (-r)) := by gcongr
      _ = 6 * C₂ * n ^ (-r) := by ring
  have : 6 * C₂ * n ^ (-r) ≤ 6 * C₂ * log (6 / δ) ^ 2 * n ^ (-r) := by
    have := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 6 * C₂ * n ^ (-r))
    nlinarith
  nlinarith

/-- **Proposition E.22, probability**: the two good events hold simultaneously with probability
at least `1 - (δ₁ + δ₂)` (union bound). -/
theorem prop_E22_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {A B : Set Ω} : P.real (A ∩ B)ᶜ ≤ P.real Aᶜ + P.real Bᶜ := by
  rw [compl_inter]; exact measureReal_union_le _ _

/-! ## Proposition E.25 -/

/-- Refined expectation split: `X ≤ a` on `F`, `X ≤ b` on `Fᶜ`, `P(Fᶜ) ≤ δ` ⇒ `E X ≤ a + bδ`. -/
theorem expectation_split' {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsProbabilityMeasure μ] {X : S → ℝ} (hX : Integrable X μ)
    {F : Set S} (hF : MeasurableSet F) {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hXa : ∀ s ∈ F, X s ≤ a) (hXb : ∀ s ∈ Fᶜ, X s ≤ b) (hδ : μ.real Fᶜ ≤ δ) :
    ∫ s, X s ∂μ ≤ a + b * δ := by
  rw [← integral_add_compl hF hX]
  have h1 : ∫ s in F, X s ∂μ ≤ a := by
    calc ∫ s in F, X s ∂μ ≤ ∫ _s in F, a ∂μ :=
          setIntegral_mono_on hX.integrableOn (integrable_const _) hF hXa
      _ = μ.real F * a := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * a := by gcongr; exact measureReal_le_one
      _ = a := one_mul a
  have h2 : ∫ s in Fᶜ, X s ∂μ ≤ b * δ := by
    calc ∫ s in Fᶜ, X s ∂μ ≤ ∫ _s in Fᶜ, b ∂μ :=
          setIntegral_mono_on hX.integrableOn (integrable_const _) hF.compl hXb
      _ = μ.real Fᶜ * b := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ δ * b := by gcongr
      _ = b * δ := mul_comm _ _
  linarith

/-- **Proposition E.25, decomposition (63)–(66)**. Let `f̃ = 1_E f^{NN}` be the truncated network.
If `‖f^{NN} - f^{NTK}‖² ≤ a` on `E` (Remark E.23: `E ⊂ E_NN`), `‖f^{NTK}‖ ≤ b` everywhere
(Lemma E.15: `b = κ B t_op`), `‖f^{NTK} - f⋆‖² ≤ c` on `E_NTK` (Lemma E.21), `‖f⋆‖ ≤ B`,
`P(Eᶜ) ≤ δ_E`, `P(E_NTKᶜ) ≤ δ_N`, then
`E‖f̃ - f⋆‖² ≤ 2(a + b² δ_E) + 2(c + 2(b² + B²) δ_N)`. -/
theorem prop_E25_decomp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Type*} [NormedAddCommGroup V] {fNN fNTK : Ω → V} {fstar : V}
    (hNN : AEStronglyMeasurable fNN P) (hNTK : AEStronglyMeasurable fNTK P)
    {E ENTK : Set Ω} (hE : MeasurableSet E) (hENTK : MeasurableSet ENTK) {a b c B δE δN : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hB : ‖fstar‖ ≤ B)
    (hon : ∀ ω ∈ E, ‖fNN ω - fNTK ω‖ ^ 2 ≤ a) (hbd : ∀ ω, ‖fNTK ω‖ ≤ b)
    (hntk : ∀ ω ∈ ENTK, ‖fNTK ω - fstar‖ ^ 2 ≤ c) (hPE : P.real Eᶜ ≤ δE)
    (hPN : P.real ENTKᶜ ≤ δN) :
    ∫ ω, ‖E.indicator fNN ω - fstar‖ ^ 2 ∂P
      ≤ 2 * (a + b ^ 2 * δE) + 2 * (c + 2 * (b ^ 2 + B ^ 2) * δN) := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) hB
  set X₁ : Ω → ℝ := fun ω => ‖E.indicator fNN ω - fNTK ω‖ ^ 2
  set X₂ : Ω → ℝ := fun ω => ‖fNTK ω - fstar‖ ^ 2
  have hX₁b : ∀ ω, X₁ ω ≤ a + b ^ 2 := by
    intro ω
    by_cases h : ω ∈ E
    · simp only [X₁, indicator_of_mem h]; nlinarith [hon ω h, sq_nonneg b]
    · simp only [X₁, indicator_of_notMem h, zero_sub, norm_neg]
      have := hbd ω
      nlinarith [norm_nonneg (fNTK ω)]
  have hX₂b : ∀ ω, X₂ ω ≤ 2 * (b ^ 2 + B ^ 2) := by
    intro ω
    have h1 : ‖fNTK ω - fstar‖ ≤ b + B :=
      (norm_sub_le _ _).trans (add_le_add (hbd ω) hB)
    have h2 : X₂ ω ≤ (b + B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (b - B)]
  have hm₁ : AEStronglyMeasurable X₁ P :=
    (((hNN.indicator hE).sub hNTK).norm).pow 2
  have hm₂ : AEStronglyMeasurable X₂ P := ((hNTK.sub aestronglyMeasurable_const).norm).pow 2
  have hi₁ : Integrable X₁ P := Integrable.of_bound hm₁ (a + b ^ 2)
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hX₁b ω)
  have hi₂ : Integrable X₂ P := Integrable.of_bound hm₂ (2 * (b ^ 2 + B ^ 2))
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hX₂b ω)
  -- pointwise `(u+v)² ≤ 2u² + 2v²`
  have hpt : ∀ ω, ‖E.indicator fNN ω - fstar‖ ^ 2 ≤ 2 * X₁ ω + 2 * X₂ ω := by
    intro ω
    have h1 : ‖E.indicator fNN ω - fstar‖ ≤ ‖E.indicator fNN ω - fNTK ω‖ + ‖fNTK ω - fstar‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    simp only [X₁, X₂]
    nlinarith [sq_nonneg (‖E.indicator fNN ω - fNTK ω‖ - ‖fNTK ω - fstar‖)]
  have hI : ∫ ω, ‖E.indicator fNN ω - fstar‖ ^ 2 ∂P ≤ ∫ ω, (2 * X₁ ω + 2 * X₂ ω) ∂P :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => by positivity)
      ((hi₁.const_mul 2).add (hi₂.const_mul 2)) (Filter.Eventually.of_forall hpt)
  rw [integral_add (hi₁.const_mul 2) (hi₂.const_mul 2), integral_const_mul,
    integral_const_mul] at hI
  have h₁ : ∫ ω, X₁ ω ∂P ≤ a + b ^ 2 * δE := by
    refine expectation_split' hi₁ hE ha (sq_nonneg b) (fun ω h => ?_) (fun ω h => ?_) hPE
    · simp only [X₁, indicator_of_mem h]; exact hon ω h
    · simp only [X₁, indicator_of_notMem h, zero_sub, norm_neg]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbd ω) 2
  have h₂ : ∫ ω, X₂ ω ∂P ≤ c + 2 * (b ^ 2 + B ^ 2) * δN :=
    expectation_split' hi₂ hENTK hc (by positivity) (fun ω h => hntk ω h)
      (fun ω _ => hX₂b ω) hPN
  linarith

/-- `P((A ∩ B ∩ C ∩ D)ᶜ) ≤ P(Aᶜ) + P(Bᶜ) + P(Cᶜ) + P(Dᶜ)` (De Morgan and a union bound). -/
theorem prob_compl_inter4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {A B C D : Set Ω} :
    P.real (A ∩ B ∩ C ∩ D)ᶜ ≤ P.real Aᶜ + P.real Bᶜ + P.real Cᶜ + P.real Dᶜ := by
  calc P.real (A ∩ B ∩ C ∩ D)ᶜ ≤ P.real (A ∩ B ∩ C)ᶜ + P.real Dᶜ := prop_E22_prob
    _ ≤ P.real (A ∩ B)ᶜ + P.real Cᶜ + P.real Dᶜ := by gcongr; exact prop_E22_prob
    _ ≤ _ := by gcongr; exact prop_E22_prob

/-- Width condition for `E_θ₀`: `m ≥ (p+2)²/(2πδ²)` ⇒ `(p+2)/√(2π) m^{-1/2} ≤ δ`. -/
theorem m_cond_gauss {p m δ : ℝ} (hp : 0 ≤ p) (hδ : 0 < δ)
    (hm : (p + 2) ^ 2 / (2 * π * δ ^ 2) ≤ m) :
    (p + 2) / sqrt (2 * π) * m ^ (-(1 / 2 : ℝ)) ≤ δ := by
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hs : m ^ (-(1 / 2 : ℝ)) = (sqrt m)⁻¹ := by
    rw [rpow_neg hm0.le, sqrt_eq_rpow]
  rw [hs, ← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity)]
  have h1 : (p + 2) ^ 2 ≤ (δ * (sqrt (2 * π) * sqrt m)) ^ 2 := by
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt hm0.le]
    rw [div_le_iff₀ (by positivity)] at hm
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1

/-- Width condition for `C`: `m ≥ (4/δ)^{1/(pϱ)}` ⇒ `4 m^{-pϱ} ≤ δ`. -/
theorem m_cond_poly {q m δ : ℝ} (hq : 0 < q) (hδ : 0 < δ) (hm : (4 / δ) ^ (1 / q) ≤ m) :
    4 * m ^ (-q) ≤ δ := by
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have h1 : 4 / δ ≤ m ^ q := by
    have := rpow_le_rpow (by positivity) hm hq.le
    rwa [← rpow_mul (by positivity), one_div_mul_cancel hq.ne', rpow_one] at this
  rw [rpow_neg hm0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hδ] at h1; linarith

/-- (64)–(67): `2(a + 4b²δ) + 2(c + 2(b² + B²)δ) ≤ 2(a + c + 12 b² δ)` when `B² ≤ 3b²`
(i.e. `n^{2(p+1)/(s(p+1)+p)} ≥ 1/(3κ²)`), so that the bound is `2(a + φ(δ))` with
`φ(δ) = C₁² ln⁴(6/δ) n^{-α} + 12 κ²B² n^{γ} δ`. -/
theorem E25_absorb {a b c B δ : ℝ} (hδ : 0 ≤ δ) (hB : B ^ 2 ≤ 3 * b ^ 2) :
    2 * (a + b ^ 2 * (4 * δ)) + 2 * (c + 2 * (b ^ 2 + B ^ 2) * δ) ≤ 2 * (a + (c + 12 * b ^ 2 * δ)) := by
  nlinarith [mul_le_mul_of_nonneg_right hB hδ]

/-- **Proposition E.25, the rate**: if at `δ = δ⋆` (the only value where it is needed, so that the
width conditions `m ≥ poly(n, 1/δ⋆)` are imposed only there) the expected error of the truncated
predictor satisfies (67),
`E(δ) ≤ 2(C₂² m^{-1/12} ln m + φ(δ))`, `φ = phiI1 C₁² (12κ²B²) α γ n`, then at
`δ = δ⋆ ∈ (0,1)` (Lemma I.1), using Lemma I.3 (with exponent `(α+γ)/3 < 4/3`) and Lemma I.8
(`m ≥ n^{12}(ln n)^{12}`):
`E(δ⋆) ≤ 2(24 C₂² + 27 C₁² A₁) (ln n)⁴ n^{-α}`. -/
theorem prop_E25_rate {C₁ C₂ K α γ n m : ℝ} (hC₁ : 0 < C₁) (hK : 0 < K) (hα : 0 < α)
    (hα1 : α ≤ 1) (hγ : 0 < γ) (hαγ : (α + γ) / 3 < 4 / 3) (hn : 3 ≤ n)
    (hn1 : 4 * C₁ ^ 2 * log 6 ^ 3 / (12 * K) < n ^ (α + γ))
    (hn2 : (exp 1 / (12 * K / (18 * C₁ ^ 2)) ^ (1 / 3 : ℝ)) ^ (1 / ((α + γ) / 3)) ≤ n)
    (hm : n ^ (12 : ℝ) * log n ^ ((12 : ℝ) * 1) ≤ m) (Eerr : ℝ → ℝ)
    (hdec : Eerr (deltaStar (C₁ ^ 2) (12 * K) α γ n) ≤ 2 * (C₂ ^ 2 * (m ^ (-(1 / 12 : ℝ)) * log m)
      + phiI1 (C₁ ^ 2) (12 * K) α γ n (deltaStar (C₁ ^ 2) (12 * K) α γ n))) :
    let κ' := (12 * K / (18 * C₁ ^ 2)) ^ (1 / 3 : ℝ)
    let A₁ := 4 * (4 / 3 : ℝ) ^ 3 + 3 * (4 / 3) ^ 4 + 12 * ((4 / 3) ^ 2 + (4 / 3) ^ 3) * |log κ'|
      + (12 * (4 / 3) + 18 * (4 / 3) ^ 2) * log κ' ^ 2 + (4 + 12 * (4 / 3)) * |log κ'| ^ 3
      + 3 * log κ' ^ 4
    0 < deltaStar (C₁ ^ 2) (12 * K) α γ n ∧ deltaStar (C₁ ^ 2) (12 * K) α γ n < 1 ∧
      Eerr (deltaStar (C₁ ^ 2) (12 * K) α γ n)
        ≤ 2 * (24 * C₂ ^ 2 + 27 * C₁ ^ 2 * A₁) * log n ^ 4 * n ^ (-α) := by
  intro κ' A₁
  have hn0 : 0 < n := by linarith
  have hC1 : 0 < C₁ ^ 2 := by positivity
  have hK12 : 0 < 12 * K := by positivity
  have hpos := deltaStar_pos (α := α) (γ := γ) hC1 hK12 hn0
  have hlt := deltaStar_lt_one (α := α) (γ := γ) hC1 hK12 hn0 hn1
  refine ⟨hpos, hlt, ?_⟩
  have h1 := hdec
  rw [lemma_I1_value hC1 hK12 hn0] at h1
  -- Lemma I.3
  have hne : exp 1 ≤ n := exp_one_le_three.trans hn
  have hI3 := lemma_I3 (α := (α + γ) / 3) (γ := 4 / 3) (κ := κ') (x := n) (by positivity) hαγ
    (by positivity) hne hn2
  have hz : zI1 (C₁ ^ 2) (12 * K) α γ n = n ^ ((α + γ) / 3) * κ' := rfl
  rw [← hz] at hI3
  -- Lemma I.8
  have hI8 := lemma_I8 (a := 12) (b := 1) hn (by norm_num) (by norm_num) le_rfl hm
  rw [rpow_one, rpow_one, rpow_one] at hI8
  have hninv : n⁻¹ ≤ n ^ (-α) := by
    rw [← rpow_neg_one]; exact rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hlogn : 1 ≤ log n := by rw [le_log_iff_exp_le hn0]; exact hne
  have hl4 : 1 ≤ log n ^ 4 := one_le_pow₀ hlogn
  have hna : 0 < n ^ (-α) := by positivity
  have hW := lambertW_nonneg (zI1 (C₁ ^ 2) (12 * K) α γ n)
  have hA : 0 ≤ A₁ := by simp only [A₁]; positivity
  have hm1 : C₂ ^ 2 * (m ^ (-(1 / 12 : ℝ)) * log m) ≤ 24 * C₂ ^ 2 * log n ^ 4 * n ^ (-α) := by
    have : m ^ (-(1 / 12 : ℝ)) * log m ≤ 24 * n ^ (-α) := by
      calc _ ≤ 12 * (1 + 1) * n⁻¹ := hI8
        _ ≤ 24 * n ^ (-α) := by linarith
    calc C₂ ^ 2 * (m ^ (-(1 / 12 : ℝ)) * log m) ≤ C₂ ^ 2 * (24 * n ^ (-α)) :=
          mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ ≤ C₂ ^ 2 * (24 * n ^ (-α) * log n ^ 4) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hl4) (sq_nonneg _)
      _ = _ := by ring
  have hphi : 27 * C₁ ^ 2 * lambertW (zI1 (C₁ ^ 2) (12 * K) α γ n) ^ 3
      * (3 * lambertW (zI1 (C₁ ^ 2) (12 * K) α γ n) + 4) * n ^ (-α)
      ≤ 27 * C₁ ^ 2 * A₁ * log n ^ 4 * n ^ (-α) := by
    have e : 27 * C₁ ^ 2 * lambertW (zI1 (C₁ ^ 2) (12 * K) α γ n) ^ 3
        * (3 * lambertW (zI1 (C₁ ^ 2) (12 * K) α γ n) + 4) * n ^ (-α)
        = 27 * C₁ ^ 2 * n ^ (-α) * (lambertW (zI1 (C₁ ^ 2) (12 * K) α γ n) ^ 3
          * (3 * lambertW (zI1 (C₁ ^ 2) (12 * K) α γ n) + 4)) := by ring
    rw [e]
    calc _ ≤ 27 * C₁ ^ 2 * n ^ (-α) * (A₁ * log n ^ 4) :=
          mul_le_mul_of_nonneg_left hI3 (by positivity)
      _ = _ := by ring
  calc _ ≤ _ := h1
    _ ≤ 2 * (24 * C₂ ^ 2 * log n ^ 4 * n ^ (-α) + 27 * C₁ ^ 2 * A₁ * log n ^ 4 * n ^ (-α)) := by
        gcongr
    _ = _ := by ring

/-! ## Proposition D.4 -/

/-- Volume comparison bound on the size of a maximal `ε`-separated set ([89, Prop. 4.2.10]):
`N ≤ (1 + 2 diam/ε)^d ≤ (3 diam/ε)^d` whenever `ε ≤ diam`. -/
theorem covering_card_le {D ε : ℝ} {d : ℕ} (hε : 0 < ε) (hεD : ε ≤ D) :
    (1 + 2 * D / ε) ^ d ≤ (3 * D / ε) ^ d := by
  have hD : 0 < D := lt_of_lt_of_le hε hεD
  apply pow_le_pow_left₀ (by positivity)
  rw [show 3 * D / ε = 1 * (D / ε) + 2 * D / ε by ring]
  have : 1 ≤ D / ε := by rw [le_div_iff₀ hε]; linarith
  linarith

/-- The bound `ln L⋆_Ψ ≤ C_Ψ (ln n + ln(1/δ))` with `C_Ψ = |ln(2Gκc₃)| + 4 + 8/p`, from
`L⋆_Ψ ≤ 2Gκ n λ⋆⁻¹` and Corollary E.10 (`λ⋆⁻¹ ≤ c₃ n^{8/p} δ^{-4/p} (ln n + ln(1/δ))³`). -/
theorem log_LPsi_le {G κ c₃ n δ LΨ linv p : ℝ} (hp : 2 ≤ p) (hG : 0 < G) (hκ : 0 < κ)
    (hc₃ : 0 < c₃) (hn : 3 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hLΨ0 : 0 < LΨ)
    (_hlinv0 : 0 < linv) (hLΨ : LΨ ≤ 2 * G * κ * n * linv)
    (hlinv : linv ≤ c₃ * n ^ (8 / p) * δ ^ (-(4 / p)) * (log n + log (1 / δ)) ^ 3) :
    log LΨ ≤ (|log (2 * G * κ * c₃)| + 4 + 8 / p) * (log n + log (1 / δ)) := by
  have hn0 : 0 < n := by linarith
  have hlogn : 1 ≤ log n := by rw [le_log_iff_exp_le hn0]; exact exp_one_le_three.trans hn
  have hlogδ : 0 ≤ log (1 / δ) := log_nonneg (one_le_one_div hδ0 hδ1.le)
  set L := log n + log (1 / δ)
  have hL1 : 1 ≤ L := by linarith
  have hp0 : 0 < p := by linarith
  have hB : 0 < c₃ * n ^ (8 / p) * δ ^ (-(4 / p)) * L ^ 3 := by positivity
  have h1 : log LΨ ≤ log (2 * G * κ * n * (c₃ * n ^ (8 / p) * δ ^ (-(4 / p)) * L ^ 3)) :=
    log_le_log hLΨ0 (hLΨ.trans (by gcongr))
  have h2 : log (2 * G * κ * n * (c₃ * n ^ (8 / p) * δ ^ (-(4 / p)) * L ^ 3))
      = log (2 * G * κ * c₃) + log n + 8 / p * log n + 4 / p * log (1 / δ) + 3 * log L := by
    have hδl : log (δ ^ (-(4 / p))) = 4 / p * log (1 / δ) := by
      rw [log_rpow hδ0, one_div, log_inv]; ring
    rw [show 2 * G * κ * n * (c₃ * n ^ (8 / p) * δ ^ (-(4 / p)) * L ^ 3)
        = (2 * G * κ * c₃) * n * n ^ (8 / p) * δ ^ (-(4 / p)) * L ^ 3 by ring]
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_rpow hn0, hδl, log_pow]
    push_cast; ring
  have h3 : log L ≤ L := (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h4 : 4 / p ≤ 8 / p := div_le_div_of_nonneg_right (by norm_num) hp0.le
  have h5 : 4 / p * log (1 / δ) ≤ 8 / p * log (1 / δ) := mul_le_mul_of_nonneg_right h4 hlogδ
  have h6 : log (2 * G * κ * c₃) ≤ |log (2 * G * κ * c₃)| * L :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hL1)
  have h7 : 8 / p * log n + 8 / p * log (1 / δ) = 8 / p * L := by simp only [L]; ring
  rw [h2] at h1
  nlinarith

/-- `ln N ≤ c d (ln n + ln(1/δ))` with `c = |ln(3 diam)| + C_Ψ + 1`, from
`N ≤ (3 diam/ε)^d`, `ε = (L⋆_Ψ)⁻¹ n^{-r}`, `r ≤ 1`. -/
theorem log_N_le {N D LΨ n δ r CΨ : ℝ} {d : ℕ} (hd : 1 ≤ d) (hD : 0 < D) (hLΨ : 0 < LΨ)
    (hn : 3 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1) (_hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hN0 : 0 < N)
    (hN : N ≤ (3 * D / (LΨ⁻¹ * n ^ (-r))) ^ d)
    (hlogLΨ : log LΨ ≤ CΨ * (log n + log (1 / δ))) :
    log N ≤ (|log (3 * D)| + CΨ + 1) * d * (log n + log (1 / δ)) := by
  have hn0 : 0 < n := by linarith
  have hlogn : 1 ≤ log n := by rw [le_log_iff_exp_le hn0]; exact exp_one_le_three.trans hn
  have hlogδ : 0 ≤ log (1 / δ) := log_nonneg (one_le_one_div hδ0 hδ1.le)
  set L := log n + log (1 / δ)
  have hL1 : 1 ≤ L := by linarith
  have hε : 3 * D / (LΨ⁻¹ * n ^ (-r)) = 3 * D * LΨ * n ^ r := by
    rw [rpow_neg hn0.le]; field_simp
  rw [hε] at hN
  have h1 : log N ≤ d * (log (3 * D) + log LΨ + r * log n) := by
    have := log_le_log hN0 hN
    rw [log_pow, log_mul (by positivity) (by positivity), log_mul (by positivity) hLΨ.ne',
      log_rpow hn0] at this
    exact this
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : log (3 * D) + log LΨ + r * log n ≤ (|log (3 * D)| + CΨ + 1) * L := by
    have a1 : log (3 * D) ≤ |log (3 * D)| * L :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hL1)
    have a2 : r * log n ≤ L := by
      calc r * log n ≤ 1 * log n := mul_le_mul_of_nonneg_right hr1 (by linarith)
        _ ≤ L := by simp only [L]; linarith
    nlinarith
  calc log N ≤ d * (log (3 * D) + log LΨ + r * log n) := h1
    _ ≤ d * ((|log (3 * D)| + CΨ + 1) * L) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- `ln(6N/δ) ≤ (c + 2) d (ln n + ln(1/δ))` using `ln 6 ≤ 2 ln n` for `n ≥ 3`, `d ≥ 1`. -/
theorem log_6N_le {N n δ c : ℝ} {d : ℕ} (hd : 1 ≤ d) (_hc : 0 ≤ c) (hn : 3 ≤ n) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hN0 : 0 < N) (hlogN : log N ≤ c * d * (log n + log (1 / δ))) :
    log (6 * N / δ) ≤ (c + 2) * d * (log n + log (1 / δ)) := by
  have hn0 : 0 < n := by linarith
  have hlogδ : 0 ≤ log (1 / δ) := log_nonneg (one_le_one_div hδ0 hδ1.le)
  have h6 : log 6 ≤ 2 * log n := by
    rw [← log_rpow hn0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
    exact log_le_log (by norm_num) (by nlinarith)
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have e : log (6 * N / δ) = log 6 + log N + log (1 / δ) := by
    rw [div_eq_mul_one_div, log_mul (by positivity) (by positivity),
      log_mul (by norm_num) hN0.ne']
  rw [e]
  have hlogn : 0 ≤ log n := log_nonneg (by linarith)
  have : 2 * log n + log (1 / δ) ≤ 2 * d * (log n + log (1 / δ)) := by nlinarith
  nlinarith

/-- `(u + v)⁴ ≤ 8(u⁴ + v⁴)`. -/
theorem add_pow_four_le (u v : ℝ) : (u + v) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := by
  have h1 : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
  have h2 : (u ^ 2 + v ^ 2) ^ 2 ≤ 2 * (u ^ 4 + v ^ 4) := by nlinarith [sq_nonneg (u ^ 2 - v ^ 2)]
  have h3 : (u + v) ^ 4 = ((u + v) ^ 2) ^ 2 := by ring
  rw [h3]
  calc ((u + v) ^ 2) ^ 2 ≤ (2 * (u ^ 2 + v ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = 4 * (u ^ 2 + v ^ 2) ^ 2 := by ring
    _ ≤ 8 * (u ^ 4 + v ^ 4) := by linarith

/-- **Proposition D.4, union bound over the net**: if each net point fails with probability at
most `δ/N`, then all `N` net points succeed except with probability at most `δ`. -/
theorem net_union_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {N : ℕ} (hN : 0 < N) {Ek : Fin N → Set Ω} {δ : ℝ}
    (hk : ∀ k, P.real (Ek k)ᶜ ≤ δ / N) : P.real (⋂ k, Ek k)ᶜ ≤ δ := by
  rw [compl_iInter]
  calc P.real (⋃ k, (Ek k)ᶜ) ≤ ∑ k, P.real (Ek k)ᶜ := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _k : Fin N, δ / N := Finset.sum_le_sum fun k _ => hk k
    _ = δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- **Proposition D.4, uniform bound on the good event**: on `F = E_net ∩ E_λ₀`, every `ω ∈ Ω`
has `‖h^{NTK}_ω - h⋆_ω‖ ≤ c₂ ln²(6N/δ) n^{-r} + n^{-r}` (the bound at the nearest net point plus
`L⋆_Ψ ε = n^{-r}` by Lemma D.3), hence its square is `≤ 2c₂² ln⁴(6N/δ) n^{-2r} + 2 n^{-2r}`. -/
theorem prop_D4_sup_on_good {E F : Type*} [PseudoMetricSpace E] [SeminormedAddCommGroup F]
    {Ω N : Set E} {Ψ : E → F} {L ε c₂ ℓ n r : ℝ} (hL : 0 ≤ L) (hNΩ : N ⊆ Ω)
    (hnet : ∀ ω ∈ Ω, ∃ ω' ∈ N, dist ω ω' ≤ ε)
    (hLip : ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ‖Ψ ω - Ψ ω'‖ ≤ L * dist ω ω')
    (hN : ∀ ω' ∈ N, ‖Ψ ω'‖ ≤ c₂ * ℓ ^ 2 * n ^ (-r)) (hLε : L * ε = n ^ (-r)) :
    ∀ ω ∈ Ω, ‖Ψ ω‖ ^ 2 ≤ 2 * c₂ ^ 2 * ℓ ^ 4 * (n ^ (-r)) ^ 2 + 2 * (n ^ (-r)) ^ 2 := by
  intro ω hω
  have h := net_extension hL hNΩ hnet hLip hN ω hω
  rw [hLε] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (c₂ * ℓ ^ 2 * n ^ (-r) - n ^ (-r))]

/-- **Proposition D.4, the rate**: assume, for every `δ ∈ (0,1)`, the bound (28) in the form
`E(δ) ≤ R₀ + φ(δ)` where `R₀ = 2c₁² m^{-1/12} ln m + a₂ d⁴ (ln n)⁴ n^{-α} + 4 n^{-α}` and
`φ = phiI1 (a₂ d⁴) a₁ α γ n` (after `ln⁴(6N/δ) ≤ 8c'⁴d⁴((ln n)⁴ + ln⁴(6/δ))`). Then at `δ⋆` the
error is `≤ R₀ + 27 a₂ d⁴ A (ln n)⁴ n^{-α}` with `A` the constant of Lemma I.3 for the
`d`-free argument `κ' = (a₁/(18 a₂))^{1/3}`, using `W₀(z_h) ≤ W₀(κ' n^{(α+γ)/3})` for `d ≥ 1`. -/
theorem prop_D4_rate {a₁ a₂ α γ n R₀ : ℝ} {d : ℕ} (hd : 1 ≤ d) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hα : 0 < α) (hγ : 0 < γ) (hαγ : (α + γ) / 3 < 4 / 3) (hn : 3 ≤ n)
    (hn1 : 4 * (a₂ * d ^ 4) * log 6 ^ 3 / a₁ < n ^ (α + γ))
    (hn2 : (exp 1 / (a₁ / (18 * a₂)) ^ (1 / 3 : ℝ)) ^ (1 / ((α + γ) / 3)) ≤ n)
    (Eerr : ℝ → ℝ) (hdec : Eerr (deltaStar (a₂ * d ^ 4) a₁ α γ n)
      ≤ R₀ + phiI1 (a₂ * d ^ 4) a₁ α γ n (deltaStar (a₂ * d ^ 4) a₁ α γ n)) :
    let κ' := (a₁ / (18 * a₂)) ^ (1 / 3 : ℝ)
    let A := 4 * (4 / 3 : ℝ) ^ 3 + 3 * (4 / 3) ^ 4 + 12 * ((4 / 3) ^ 2 + (4 / 3) ^ 3) * |log κ'|
      + (12 * (4 / 3) + 18 * (4 / 3) ^ 2) * log κ' ^ 2 + (4 + 12 * (4 / 3)) * |log κ'| ^ 3
      + 3 * log κ' ^ 4
    0 < deltaStar (a₂ * d ^ 4) a₁ α γ n ∧ deltaStar (a₂ * d ^ 4) a₁ α γ n < 1 ∧
      Eerr (deltaStar (a₂ * d ^ 4) a₁ α γ n) ≤ R₀ + 27 * a₂ * d ^ 4 * A * log n ^ 4 * n ^ (-α) := by
  intro κ' A
  have hn0 : 0 < n := by linarith
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hC : 0 < a₂ * (d : ℝ) ^ 4 := by positivity
  have hpos := deltaStar_pos (α := α) (γ := γ) hC ha₁ hn0
  have hlt := deltaStar_lt_one (α := α) (γ := γ) hC ha₁ hn0 hn1
  refine ⟨hpos, hlt, ?_⟩
  have h1 := hdec
  rw [lemma_I1_value hC ha₁ hn0] at h1
  have hne : exp 1 ≤ n := exp_one_le_three.trans hn
  have hI3 := lemma_I3 (α := (α + γ) / 3) (γ := 4 / 3) (κ := κ') (x := n) (by positivity) hαγ
    (by positivity) hne hn2
  -- `z_h ≤ κ' n^{(α+γ)/3}` since `d ≥ 1`, and `v ↦ v³(3v+4)` composed with `W₀` is monotone
  have hzle : zI1 (a₂ * d ^ 4) a₁ α γ n ≤ n ^ ((α + γ) / 3) * κ' := by
    unfold zI1
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply rpow_le_rpow (by positivity) _ (by norm_num)
    apply div_le_div_of_nonneg_left ha₁.le (by positivity)
    have : (1 : ℝ) ≤ (d : ℝ) ^ 4 := one_le_pow₀ hd0
    nlinarith
  have hWmono : lambertW (zI1 (a₂ * d ^ 4) a₁ α γ n) ≤ lambertW (n ^ ((α + γ) / 3) * κ') := by
    by_contra h
    push_neg at h
    have hz1 := zI1_pos (α := α) (γ := γ) hC ha₁ hn0
    have := mul_exp_strictMonoOn (lambertW_nonneg _) (lambertW_nonneg _) h
    simp only at this
    rw [lambertW_mul_exp (by positivity), lambertW_mul_exp hz1.le] at this
    linarith
  set W := lambertW (zI1 (a₂ * d ^ 4) a₁ α γ n)
  set W' := lambertW (n ^ ((α + γ) / 3) * κ')
  have hW0 : 0 ≤ W := lambertW_nonneg _
  have hW'0 : 0 ≤ W' := lambertW_nonneg _
  have hmono : W ^ 3 * (3 * W + 4) ≤ W' ^ 3 * (3 * W' + 4) := by
    have := pow_le_pow_left₀ hW0 hWmono 3
    have h4 : 3 * W + 4 ≤ 3 * W' + 4 := by linarith
    exact mul_le_mul this h4 (by linarith) (pow_nonneg hW'0 3)
  have hna : 0 < n ^ (-α) := by positivity
  calc Eerr _ ≤ _ := h1
    _ = R₀ + 27 * (a₂ * d ^ 4) * n ^ (-α) * (W ^ 3 * (3 * W + 4)) := by ring
    _ ≤ R₀ + 27 * (a₂ * d ^ 4) * n ^ (-α) * (A * log n ^ 4) :=
        add_le_add_left (mul_le_mul_of_nonneg_left (hmono.trans hI3) (by positivity)) _
    _ = _ := by ring

/-! ## Proposition D.5 and Proposition 3.1 -/

/-- **Proposition D.5** is Proposition E.25 applied to the outer regression problem with
target `b⋆` (`|ỹ| ≤ B`, Assumption F): it is literally `prop_E25_rate` (with the decomposition
`prop_E25_decomp`) for the outer data. We record the resulting statement shape. -/
theorem prop_D5 {C₁ C₂ K α γ n m : ℝ} (hC₁ : 0 < C₁) (hK : 0 < K) (hα : 0 < α)
    (hα1 : α ≤ 1) (hγ : 0 < γ) (hαγ : (α + γ) / 3 < 4 / 3) (hn : 3 ≤ n)
    (hn1 : 4 * C₁ ^ 2 * log 6 ^ 3 / (12 * K) < n ^ (α + γ))
    (hn2 : (exp 1 / (12 * K / (18 * C₁ ^ 2)) ^ (1 / 3 : ℝ)) ^ (1 / ((α + γ) / 3)) ≤ n)
    (hm : n ^ (12 : ℝ) * log n ^ ((12 : ℝ) * 1) ≤ m) (Eerr : ℝ → ℝ)
    (hdec : Eerr (deltaStar (C₁ ^ 2) (12 * K) α γ n) ≤ 2 * (C₂ ^ 2 * (m ^ (-(1 / 12 : ℝ)) * log m)
      + phiI1 (C₁ ^ 2) (12 * K) α γ n (deltaStar (C₁ ^ 2) (12 * K) α γ n))) :
    ∃ C, ∃ δ, 0 < δ ∧ δ < 1 ∧ Eerr δ ≤ C * log n ^ 4 * n ^ (-α) := by
  obtain ⟨h0, h1, h2⟩ := prop_E25_rate hC₁ hK hα hα1 hγ hαγ hn hn1 hn2 hm Eerr hdec
  exact ⟨_, _, h0, h1, h2⟩

/-- **Proposition 3.1**: the two rates `e_h ≤ C₁ d⁴ (ln n_in)⁴ n_in^{-s_hγ_h}` and
`e_b ≤ C₂ (ln n_out)⁴ n_out^{-s_bγ_b}` (Propositions D.4 and D.5) combine into the hypothesis
`hrates` of `corollary_3_2`; here we record the combination with the exponent identification
`s γ = s(p+1)/(s(p+1)+p)` with `γ = (p+1)/(s(p+1)+p)`. -/
theorem prop_3_1 {eh eb C₁ C₂ d nin nout sh sb p : ℝ}
    (hD4 : eh ≤ C₁ * d ^ 4 * log nin ^ 4 * nin ^ (-(sh * (p + 1) / (sh * (p + 1) + p))))
    (hD5 : eb ≤ C₂ * log nout ^ 4 * nout ^ (-(sb * (p + 1) / (sb * (p + 1) + p)))) :
    eh ≤ C₁ * d ^ 4 * log nin ^ 4 * nin ^ (-(sh * ((p + 1) / (sh * (p + 1) + p))))
      ∧ eb ≤ C₂ * log nout ^ 4 * nout ^ (-(sb * ((p + 1) / (sb * (p + 1) + p)))) := by
  simp only [mul_div_assoc] at hD4 hD5 ⊢
  exact ⟨hD4, hD5⟩

end BilevelNTK
