/-
# Lemma E.16: Gaussian tail bound

Main results
* `gaussian_tail`: for `Z ∼ N(0, 1)` and `t > 0`, `P(|Z| ≥ t) ≤ 2/(√(2π) t) · e^{-t²/2}`, proved
  from the Gaussian density.
* `lemma_E16`: Lemma E.16. With at most `m(p + 2)/2` standard Gaussian parameters and `m ≥ 2`,
  `P(max_j |θ_{0,j}| ≥ √(3 ln m)) ≤ (p + 2)/√(2π) · m^{-1/2}`.
-/
import BilevelNTK.Auxiliary2
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Real Set MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

namespace BilevelNTK

/-- The standard Gaussian density. -/
theorem gaussianPDFReal_std (x : ℝ) :
    gaussianPDFReal 0 1 x = (sqrt (2 * π))⁻¹ * exp (-(x ^ 2 / 2)) := by
  rw [gaussianPDFReal_def]; simp [neg_div]

/-- `∫_{(t,∞)} x e^{-x²/2} dx = e^{-t²/2}`. -/
theorem integral_Ioi_mul_exp (t : ℝ) :
    IntegrableOn (fun x => x * exp (-(x ^ 2 / 2))) (Ioi t) ∧
    ∫ x in Ioi t, x * exp (-(x ^ 2 / 2)) = exp (-(t ^ 2 / 2)) := by
  set F : ℝ → ℝ := fun x => -exp (-(x ^ 2 / 2))
  have hF : ∀ x, HasDerivAt F (x * exp (-(x ^ 2 / 2))) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x := by
      have := ((hasDerivAt_pow 2 x).div_const 2).neg
      convert this using 1; push_cast; ring
    have := (h1.exp).neg
    convert this using 1; ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => -(x ^ 2 / 2)) atTop atBot := by
      apply tendsto_neg_atTop_atBot.comp
      exact (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).atTop_div_const (by norm_num)
    have := (tendsto_exp_atBot.comp h1).neg
    simpa [F] using this
  have hint : IntegrableOn (fun x => x * exp (-(x ^ 2 / 2))) (Ioi (max t 0)) :=
    integrableOn_Ioi_deriv_of_nonneg (hF _).continuousAt.continuousWithinAt
      (fun x _ => hF x) (fun x hx => mul_nonneg (le_trans (le_max_right _ _) hx.out.le)
        (exp_pos _).le) hlim
  have hint' : IntegrableOn (fun x => x * exp (-(x ^ 2 / 2))) (Ioi t) := by
    rcases le_total t 0 with h | h
    · -- on `(t, 0]` the integrand is continuous, hence integrable
      have h1 : IntegrableOn (fun x => x * exp (-(x ^ 2 / 2))) (Ioc t 0) :=
        (continuous_id.mul (continuous_exp.comp ((continuous_pow 2).div_const 2).neg)).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      have h2 : Ioi t = Ioc t 0 ∪ Ioi 0 := (Ioc_union_Ioi_eq_Ioi h).symm
      rw [h2]; rw [max_eq_right h] at hint; exact h1.union hint
    · rwa [max_eq_left h] at hint
  refine ⟨hint', ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hF t).continuousAt.continuousWithinAt
    (fun x _ => hF x) hint' hlim]
  simp [F]

/-- One-sided tail: `P(Z > t) ≤ e^{-t²/2}/(√(2π) t)` for `t > 0`. -/
theorem gaussian_tail_Ioi {t : ℝ} (ht : 0 < t) :
    (gaussianReal 0 1).real (Ioi t) ≤ (sqrt (2 * π))⁻¹ / t * exp (-(t ^ 2 / 2)) := by
  have hmass : (gaussianReal 0 1).real (Ioi t) = ∫ x in Ioi t, gaussianPDFReal 0 1 x := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun x _ => gaussianPDFReal_nonneg _ _ _)]
  obtain ⟨hint, hval⟩ := integral_Ioi_mul_exp t
  rw [hmass]
  calc ∫ x in Ioi t, gaussianPDFReal 0 1 x
      ≤ ∫ x in Ioi t, (sqrt (2 * π))⁻¹ / t * (x * exp (-(x ^ 2 / 2))) := by
        apply setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
          (hint.const_mul _) measurableSet_Ioi
        intro x hx
        rw [gaussianPDFReal_std]
        have hxt : t < x := hx
        have h1 : 1 ≤ x / t := by rw [le_div_iff₀ ht]; linarith
        have h2 : 0 < (sqrt (2 * π))⁻¹ * exp (-(x ^ 2 / 2)) := by positivity
        calc (sqrt (2 * π))⁻¹ * exp (-(x ^ 2 / 2))
            = 1 * ((sqrt (2 * π))⁻¹ * exp (-(x ^ 2 / 2))) := by ring
          _ ≤ x / t * ((sqrt (2 * π))⁻¹ * exp (-(x ^ 2 / 2))) := by gcongr
          _ = _ := by ring
    _ = (sqrt (2 * π))⁻¹ / t * exp (-(t ^ 2 / 2)) := by rw [integral_const_mul, hval]

/-- **Gaussian tail bound**: `P(|Z| ≥ t) ≤ 2/(√(2π) t) · e^{-t²/2}` for `Z ∼ N(0,1)`, `t > 0`. -/
theorem gaussian_tail {t : ℝ} (ht : 0 < t) :
    (gaussianReal 0 1).real {x | t ≤ |x|} ≤ 2 / (sqrt (2 * π) * t) * exp (-(t ^ 2 / 2)) := by
  have hpt : (gaussianReal 0 1).real {t} = 0 := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero]; simp
  have hIci : (gaussianReal 0 1).real (Ici t) ≤ (gaussianReal 0 1).real (Ioi t) := by
    calc (gaussianReal 0 1).real (Ici t) ≤ (gaussianReal 0 1).real ({t} ∪ Ioi t) := by
          refine measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)
          rcases eq_or_lt_of_le (show t ≤ x from hx) with h | h
          · left; exact h.symm
          · right; exact h
      _ ≤ (gaussianReal 0 1).real {t} + (gaussianReal 0 1).real (Ioi t) := measureReal_union_le _ _
      _ = (gaussianReal 0 1).real (Ioi t) := by rw [hpt, zero_add]
  have hsymm : (gaussianReal 0 1).real (Iic (-t)) = (gaussianReal 0 1).real (Ici t) := by
    have hmap : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    conv_lhs => rw [← hmap]
    rw [measureReal_def, Measure.map_apply measurable_neg measurableSet_Iic, measureReal_def]
    congr 2
    ext x; simp
  have hsub : {x : ℝ | t ≤ |x|} ⊆ Iic (-t) ∪ Ici t := by
    intro x hx
    simp only [mem_setOf_eq] at hx
    rcases le_total 0 x with h | h
    · right; rw [abs_of_nonneg h] at hx; exact hx
    · left; rw [abs_of_nonpos h] at hx; simp only [mem_Iic]; linarith
  have hone := gaussian_tail_Ioi ht
  calc (gaussianReal 0 1).real {x | t ≤ |x|} ≤ (gaussianReal 0 1).real (Iic (-t) ∪ Ici t) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (gaussianReal 0 1).real (Iic (-t)) + (gaussianReal 0 1).real (Ici t) :=
        measureReal_union_le _ _
    _ ≤ 2 * ((sqrt (2 * π))⁻¹ / t * exp (-(t ^ 2 / 2))) := by rw [hsymm]; linarith
    _ = 2 / (sqrt (2 * π) * t) * exp (-(t ^ 2 / 2)) := by field_simp

/-- `3 ln 2 ≥ 1`, i.e. `√(3 ln m) ≥ 1` for `m ≥ 2`. -/
theorem one_le_three_log_two : 1 ≤ 3 * log 2 := by
  have h1 : exp (1 / 3) ≤ 3 / 2 := by
    have := add_one_le_exp (-(1 / 3 : ℝ))
    have hpos := exp_pos (1 / 3 : ℝ)
    have e : exp (1 / 3 : ℝ) * exp (-(1 / 3)) = 1 := by rw [← exp_add]; simp
    nlinarith
  have : (1 / 3 : ℝ) ≤ log 2 := by
    rw [← log_exp (1 / 3)]; exact log_le_log (exp_pos _) (by linarith)
  linarith

/-- **Lemma E.16** (high-probability bound on the initial parameters). Let the `k ≤ m(p+2)/2`
distinct initial parameters `Z_j` (the `(u_{0,i})_j`, `b_{0,i}`, `v_{0,i}` for `i ≤ m/2`; the
mirrored copies coincide up to sign) be standard Gaussian random variables. For `m ≥ 2`,
`P(∃ j, |Z_j| ≥ √(3 ln m)) ≤ (p+2)/√(2π) · m^{-1/2}`. -/
theorem lemma_E16 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {Z : Fin k → Ω → ℝ} (hZ : ∀ j, Measurable (Z j))
    (hlaw : ∀ j, P.map (Z j) = gaussianReal 0 1) {m p : ℝ} (hm : 2 ≤ m)
    (hk : (k : ℝ) ≤ m * (p + 2) / 2) :
    P.real {ω | ∃ j, sqrt (3 * log m) ≤ |Z j ω|} ≤ (p + 2) / sqrt (2 * π) * m ^ (-(1 / 2 : ℝ)) := by
  have hm0 : 0 < m := by linarith
  have hlog : 1 ≤ 3 * log m := le_trans one_le_three_log_two (by
    have := log_le_log (by norm_num) hm; linarith)
  set t := sqrt (3 * log m)
  have ht1 : 1 ≤ t := by rw [show (1 : ℝ) = sqrt 1 by simp]; exact sqrt_le_sqrt hlog
  have ht : 0 < t := by linarith
  have hexp : exp (-(t ^ 2 / 2)) = m ^ (-(3 / 2 : ℝ)) := by
    rw [sq_sqrt (by linarith), rpow_def_of_pos hm0]; congr 1; ring
  -- each coordinate
  have hj : ∀ j, P.real {ω | t ≤ |Z j ω|} ≤ 2 / (sqrt (2 * π) * t) * exp (-(t ^ 2 / 2)) := by
    intro j
    have hmeas : MeasurableSet {x : ℝ | t ≤ |x|} := measurableSet_le measurable_const measurable_abs
    have : P.real {ω | t ≤ |Z j ω|} = (gaussianReal 0 1).real {x | t ≤ |x|} := by
      rw [← hlaw j, measureReal_def, measureReal_def, Measure.map_apply (hZ j) hmeas]; rfl
    rw [this]; exact gaussian_tail ht
  -- union bound
  have hunion : P.real {ω | ∃ j, t ≤ |Z j ω|} ≤ ∑ j : Fin k, P.real {ω | t ≤ |Z j ω|} := by
    have : {ω | ∃ j, t ≤ |Z j ω|} = ⋃ j, {ω | t ≤ |Z j ω|} := by ext ω; simp
    rw [this]
    exact measureReal_iUnion_fintype_le _
  have hsum : ∑ j : Fin k, P.real {ω | t ≤ |Z j ω|}
      ≤ k * (2 / (sqrt (2 * π) * t) * exp (-(t ^ 2 / 2))) := by
    calc _ ≤ ∑ _j : Fin k, 2 / (sqrt (2 * π) * t) * exp (-(t ^ 2 / 2)) :=
          Finset.sum_le_sum fun j _ => hj j
      _ = _ := by simp
  have hπ : 0 < sqrt (2 * π) := sqrt_pos.2 (by positivity)
  have hsplit : m * m ^ (-(3 / 2 : ℝ)) = m ^ (-(1 / 2 : ℝ)) := by
    rw [← rpow_one_add' hm0.le (by norm_num)]; norm_num
  calc P.real {ω | ∃ j, t ≤ |Z j ω|} ≤ k * (2 / (sqrt (2 * π) * t) * exp (-(t ^ 2 / 2))) :=
        hunion.trans hsum
    _ ≤ m * (p + 2) / 2 * (2 / (sqrt (2 * π) * 1) * m ^ (-(3 / 2 : ℝ))) := by
        rw [hexp]
        have hb : 2 / (sqrt (2 * π) * t) ≤ 2 / (sqrt (2 * π) * 1) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          exact mul_le_mul_of_nonneg_left ht1 hπ.le
        have h0 : 0 ≤ 2 / (sqrt (2 * π) * t) * m ^ (-(3 / 2 : ℝ)) := by positivity
        calc (k : ℝ) * (2 / (sqrt (2 * π) * t) * m ^ (-(3 / 2 : ℝ)))
            ≤ m * (p + 2) / 2 * (2 / (sqrt (2 * π) * t) * m ^ (-(3 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_right hk h0
          _ ≤ _ := by
              apply mul_le_mul_of_nonneg_left _ (le_trans (Nat.cast_nonneg k) hk)
              exact mul_le_mul_of_nonneg_right hb (by positivity)
    _ = (p + 2) / sqrt (2 * π) * m ^ (-(1 / 2 : ℝ)) := by
        rw [← hsplit]; field_simp

end BilevelNTK
