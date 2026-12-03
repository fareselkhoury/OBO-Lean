/-
# Non-vacuity checks

A theorem whose hypotheses can never hold at the same time proves nothing. For the hypothesis
bundles most at risk, we give concrete instances in which all hypotheses hold, by applying the
theorems to them.

Main results
* `lemma_E21_nonvacuous`: Corollary E.20 (`HE20`) together with all other hypotheses of
  `lemma_E21`.
* `muEx_hyps`, `cor_G9_nonvacuous`: Mercer eigenvalues with the parity gap of Corollary G.9.
* `prop_E25_nonvacuous`: all hypotheses of `prop_E25`.
* `prop_D4_nonvacuous`: all hypotheses of `prop_D4`.
-/
import BilevelNTK.EndToEnd
import BilevelNTK.SphereSpectral

open Set Real MeasureTheory ProbabilityTheory

noncomputable section

namespace BilevelNTK

namespace Sanity

/-! ## Corollary E.20 / Lemma E.21 -/

/-- `HE20` is satisfiable (by a zero-error estimator), together with all other hypotheses of
`lemma_E21`: decay `λ_i = (i+1)^{-β}`, a bounded kernel, bounded moments, a source condition. -/
theorem lemma_E21_nonvacuous : ∃ C : ℝ, 0 < C := by
  have hdecay : HasDecayRate (fun i : ℕ => ((i : ℝ) + 1) ^ (-(((1 : ℝ) + 1) / 1))) (((1 : ℝ) + 1) / 1) 1 1 :=
    ⟨by norm_num, one_pos, one_pos, fun i => ⟨by simp, by simp⟩⟩
  have hE20 : HE20 (Measure.dirac ()) (fun _ _ _ => (0 : ℝ))
      (fun i : ℕ => ((i : ℝ) + 1) ^ (-(((1 : ℝ) + 1) / 1))) (fun (_ _ : Unit) => (0 : ℝ))
      (fun _ => 0) (fun _ => 0) := by
    intro κ Q J ζ γ cγ _ _ _ _ _ _ _ _ _ _ _ _
    refine ⟨1, one_pos, fun n _ δ _ _ => ?_⟩
    have : {ω : Unit | (0 : ℝ) ≤ 1 * log (6 / δ) ^ 2 * (n : ℝ) ^ (-((ζ / (2 * ζ + γ)))) } = univ :=
      eq_univ_of_forall fun _ => by show (0 : ℝ) ≤ _; positivity
    simp only [this, measureReal_univ_eq_one]; linarith
  obtain ⟨C, hC, -⟩ := lemma_E21 (p := 1) (s := 1) (κ := 1) (B := 1) one_pos (by norm_num)
    (by norm_num) le_rfl (fun _ _ => by norm_num) one_pos (fun _ _ => by norm_num)
    ⟨fun _ => 0, by simpa using (summable_zero : Summable fun _ : ℕ => (0 : ℝ)), fun i => by simp⟩
    hdecay hE20
  exact ⟨C, hC⟩

/-! ## Corollary G.9: Mercer eigenvalues with the parity gap -/

open Classical in
/-- Eigenvalues `μ_k = k^{-e}` on `{1} ∪ 2ℕ` (`μ₀ = 1`) and `0` on odd `k ≥ 3` satisfy all
hypotheses of `mu_two_sided` and of `cor_G9_sub` / `cor_G9_sup`. -/
def muEx (e : ℝ) (k : ℕ) : ℝ := if k = 1 ∨ Even k then (if k = 0 then 1 else (k : ℝ) ^ (-e)) else 0

theorem muEx_hyps {e : ℝ} :
    (∀ k : ℕ, (k = 1 ∨ Even k) → 0 < muEx e k) ∧ (∀ k : ℕ, Odd k → 3 ≤ k → muEx e k = 0) ∧
    (∀ η > 0, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → (k = 1 ∨ Even k) →
      |muEx e k * (k : ℝ) ^ e - 1| < η) := by
  refine ⟨fun k hk => ?_, fun k ho h3 => ?_, fun η hη => ⟨1, fun k hk hg => ?_⟩⟩
  · unfold muEx; rw [if_pos hk]; split_ifs with h0
    · exact one_pos
    · exact rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero h0) _
  · unfold muEx; rw [if_neg]; rw [good_iff, not_not]; exact ⟨ho, h3⟩
  · unfold muEx
    rw [if_pos hg, if_neg (by omega)]
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    rw [← rpow_add hk0, neg_add_cancel, rpow_zero, sub_self, abs_zero]; exact hη

theorem cor_G9_nonvacuous {e : ℝ} (he : 0 < e) :
    ∃ c C', 0 < c ∧ 0 < C' ∧ ∀ k : ℕ, (k = 1 ∨ Even k) →
      c * (1 + (k : ℝ)) ^ e ≤ (muEx e k)⁻¹ ∧ (muEx e k)⁻¹ ≤ C' * (1 + (k : ℝ)) ^ e :=
  mu_two_sided he one_pos muEx_hyps.1 muEx_hyps.2.2

/-! ## Proposition E.25 -/

theorem log_six_lt_two : log 6 < 2 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have h := quadratic_le_exp_of_nonneg (x := 1) zero_le_one
  have : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
  rw [this]; nlinarith

/-- All hypotheses of the end-to-end `prop_E25` hold simultaneously in a concrete instance
(one-point probability space, `n = 3`, `C₁ = 1`, `C₂ = 0`, `K = 100`, `α = 1/2`, `γ = 1`,
`m = 3^{12} (ln 3)^{12}`). -/
theorem prop_E25_nonvacuous :
    ∃ δs : ℝ, 0 < δs ∧ δs < 1 := by
  have hn0 : (0 : ℝ) < 3 := by norm_num
  have hlog3 : 1 ≤ log (3 : ℝ) := by
    rw [le_log_iff_exp_le hn0]; exact exp_one_le_three
  have hm1 : (1 : ℝ) ≤ (3 : ℝ) ^ (12 : ℝ) * log 3 ^ ((12 : ℝ) * 1) := by
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ (12 : ℝ) := one_le_rpow (by norm_num) (by norm_num)
    have h2 : (1 : ℝ) ≤ log 3 ^ ((12 : ℝ) * 1) := one_le_rpow hlog3 (by norm_num)
    nlinarith
  have hn1 : 4 * (1 : ℝ) ^ 2 * log 6 ^ 3 / (12 * 100) < (3 : ℝ) ^ ((1 / 2 : ℝ) + 1) := by
    have h6 := log_six_lt_two
    have h60 : 0 < log (6 : ℝ) := log_pos (by norm_num)
    have : log (6 : ℝ) ^ 3 < 8 := by nlinarith [pow_lt_pow_left₀ h6 h60.le (by norm_num : 3 ≠ 0)]
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ ((1 / 2 : ℝ) + 1) := one_le_rpow (by norm_num) (by norm_num)
    have : 4 * (1 : ℝ) ^ 2 * log 6 ^ 3 / (12 * 100) < 1 := by
      rw [div_lt_one (by norm_num)]; nlinarith
    linarith
  have hn2 : (exp 1 / (12 * 100 / (18 * (1 : ℝ) ^ 2)) ^ (1 / 3 : ℝ)) ^ (1 / (((1 / 2 : ℝ) + 1) / 3))
      ≤ 3 := by
    have hcube : (3 : ℝ) ≤ (12 * 100 / (18 * (1 : ℝ) ^ 2)) ^ (1 / 3 : ℝ) := by
      have h27 : ((27 : ℝ)) ^ (1 / 3 : ℝ) = 3 := by
        rw [show (27 : ℝ) = 3 ^ (3 : ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
      calc (3 : ℝ) = (27 : ℝ) ^ (1 / 3 : ℝ) := h27.symm
        _ ≤ _ := rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have hbase : exp 1 / (12 * 100 / (18 * (1 : ℝ) ^ 2)) ^ (1 / 3 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact exp_one_le_three.trans hcube
    have := rpow_le_one (by positivity) hbase (by norm_num : (0 : ℝ) ≤ 1 / (((1 / 2 : ℝ) + 1) / 3))
    linarith
  have h := prop_E25 (Ω := Unit) (P := Measure.dirac ()) (V := ℝ) (fNN := fun _ => 0)
    (fNTK := fun _ => 0) (fstar := 0) aestronglyMeasurable_const aestronglyMeasurable_const
    (A := univ) (B := univ) (C := univ) (D := univ) (ENTK := univ) MeasurableSet.univ
    MeasurableSet.univ MeasurableSet.univ MeasurableSet.univ MeasurableSet.univ
    (C₁ := 1) (C₂ := 0) (K := 100) (Bs := 0) (α := 1 / 2) (γ := 1) (n := 3)
    (m := (3 : ℝ) ^ (12 : ℝ) * log 3 ^ ((12 : ℝ) * 1)) rfl one_pos (by norm_num) (by norm_num)
    (by norm_num) one_pos (by norm_num) (by norm_num) hn1 hn2 le_rfl hm1 (by simp)
    (by rw [rpow_one]; norm_num) (fun _ => by rw [rpow_one]; norm_num) (fun _ _ => by simp)
    (fun _ _ => by simp; positivity)
    (by simp; exact (deltaStar_pos (by norm_num) (by norm_num) hn0).le)
    (by simp; exact (deltaStar_pos (by norm_num) (by norm_num) hn0).le)
    (by simp; exact (deltaStar_pos (by norm_num) (by norm_num) hn0).le)
    (by simp; exact (deltaStar_pos (by norm_num) (by norm_num) hn0).le)
    (by simp; exact (deltaStar_pos (by norm_num) (by norm_num) hn0).le)
  exact ⟨_, h.1, h.2.1⟩

/-! ## Proposition D.4 -/

/-- All hypotheses of the end-to-end `prop_D4` hold simultaneously in a concrete instance
(one-point parameter set, one-point probability space, zero predictors, `n = 3`, `p = 2`,
`r = γ = 1/4`, `c₂ = 1`, `2Gκc₃ = 1`, `3 diam = 1`, `K = 100 a₂`, `m = 1`). -/
theorem prop_D4_nonvacuous : ∃ δs : ℝ, 0 < δs ∧ δs < 1 := by
  set a₂ : ℝ := 32 * 1 ^ 2 * 11 ^ 4 * ((1 : ℕ) : ℝ) ^ 4 with ha₂
  set K : ℝ := 100 * a₂ with hK
  have ha₂pos : 0 < a₂ := by rw [ha₂]; norm_num
  have hKpos : 0 < K := by rw [hK]; positivity
  have hn0 : (0 : ℝ) < 3 := by norm_num
  have hc' : (11 : ℝ) = (|log (3 * (1 / 3 : ℝ))| + (|log (2 * (1 / 2 : ℝ) * 1 * 1)| + 4 + 8 / 2) + 1) + 2 := by
    norm_num
  have hlog6 : log (6 : ℝ) ^ 3 < 8 := by
    have h6 := Sanity.log_six_lt_two
    have h60 : 0 < log (6 : ℝ) := log_pos (by norm_num)
    nlinarith [pow_lt_pow_left₀ h6 h60.le (by norm_num : 3 ≠ 0)]
  have hn1 : 4 * (32 * (1 : ℝ) ^ 2 * 11 ^ 4 * ((1 : ℕ) : ℝ) ^ 4) * log 6 ^ 3 / (16 * K + 8 * 0 ^ 2)
      < (3 : ℝ) ^ (2 * (1 / 4 : ℝ) + 2 * (1 / 4)) := by
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (2 * (1 / 4 : ℝ) + 2 * (1 / 4)) := one_le_rpow (by norm_num) (by norm_num)
    have : 4 * (32 * (1 : ℝ) ^ 2 * 11 ^ 4 * ((1 : ℕ) : ℝ) ^ 4) * log 6 ^ 3 / (16 * K + 8 * 0 ^ 2) < 1 := by
      rw [div_lt_one (by positivity), hK, ha₂]; norm_num; nlinarith
    linarith
  have hn2 : (exp 1 / ((16 * K + 8 * 0 ^ 2) / (18 * (32 * (1 : ℝ) ^ 2 * 11 ^ 4))) ^ (1 / 3 : ℝ))
      ^ (1 / ((2 * (1 / 4 : ℝ) + 2 * (1 / 4)) / 3)) ≤ 3 := by
    have hcube : (3 : ℝ) ≤ ((16 * K + 8 * 0 ^ 2) / (18 * (32 * (1 : ℝ) ^ 2 * 11 ^ 4))) ^ (1 / 3 : ℝ) := by
      have h27 : ((27 : ℝ)) ^ (1 / 3 : ℝ) = 3 := by
        rw [show (27 : ℝ) = 3 ^ (3 : ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
      calc (3 : ℝ) = (27 : ℝ) ^ (1 / 3 : ℝ) := h27.symm
        _ ≤ _ := rpow_le_rpow (by norm_num) (by rw [hK, ha₂]; norm_num) (by norm_num)
    have hbase : exp 1 / ((16 * K + 8 * 0 ^ 2) / (18 * (32 * (1 : ℝ) ^ 2 * 11 ^ 4))) ^ (1 / 3 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact exp_one_le_three.trans hcube
    have := rpow_le_one (by positivity) hbase
      (by norm_num : (0 : ℝ) ≤ 1 / ((2 * (1 / 4 : ℝ) + 2 * (1 / 4)) / 3))
    linarith
  set δs := deltaStar (32 * (1 : ℝ) ^ 2 * 11 ^ 4 * ((1 : ℕ) : ℝ) ^ 4) (16 * K + 8 * 0 ^ 2)
    (2 * (1 / 4)) (2 * (1 / 4)) 3 with hδs
  have hδpos : 0 < δs := deltaStar_pos (by norm_num) (by positivity) hn0
  have hδlt : δs < 1 := deltaStar_lt_one (by norm_num) (by positivity) hn0 hn1
  have hlog3 : 1 ≤ log (3 : ℝ) := by rw [le_log_iff_exp_le hn0]; exact exp_one_le_three
  have hlδ : 0 ≤ log (1 / δs) := log_nonneg (one_le_one_div hδpos hδlt.le)
  have hlinv : (1 : ℝ) ≤ 1 * (3 : ℝ) ^ (8 / (2 : ℝ)) * δs ^ (-(4 / (2 : ℝ)))
      * (log 3 + log (1 / δs)) ^ 3 := by
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ (8 / (2 : ℝ)) := one_le_rpow (by norm_num) (by norm_num)
    have h2 : (1 : ℝ) ≤ δs ^ (-(4 / (2 : ℝ))) :=
      one_le_rpow_of_pos_of_le_one_of_nonpos hδpos hδlt.le (by norm_num)
    have h3 : (1 : ℝ) ≤ (log 3 + log (1 / δs)) ^ 3 := one_le_pow₀ (by linarith)
    have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    linarith
  have hcover : ((1 : ℕ) : ℝ) ≤ (3 * (1 / 3 : ℝ) / ((1 : ℝ)⁻¹ * (3 : ℝ) ^ (-(1 / 4 : ℝ)))) ^ (1 : ℕ) := by
    rw [pow_one, inv_one, one_mul, show 3 * (1 / 3 : ℝ) = 1 by norm_num]
    push_cast
    exact one_le_one_div (by positivity) (rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))
  haveI : Nonempty ({(0 : ℝ)} : Set ℝ) := ⟨⟨0, rfl⟩⟩
  have hzero : (fun s : Unit => ⨆ ω : ({(0 : ℝ)} : Set ℝ), ‖(fun _ _ => (0 : ℝ)) ω.1 s
      - (fun _ _ => (0 : ℝ)) ω.1 s‖ ^ 2) = fun _ => 0 := by
    funext s; simp
  have hzero2 : (fun s : Unit => ⨆ ω : ({(0 : ℝ)} : Set ℝ), ‖(fun _ _ => (0 : ℝ)) ω.1 s
      - (fun _ => (0 : ℝ)) ω.1‖ ^ 2) = fun _ => 0 := by
    funext s; simp
  have h := prop_D4 (S := Unit) (P := Measure.dirac ()) (E := ℝ) (V := ℝ) (Ωp := {(0 : ℝ)})
    (hhat := fun _ _ => 0) (hNTK := fun _ _ => 0) (hstar := fun _ => 0)
    (Eh := univ) (Elam := univ) (N := 1) (ωk := fun _ => 0) (Ek := fun _ => univ)
    (LΨ := 1) (linv := 1) (c₁ := 0) (c₂ := 1) (c₃ := 1) (K := K) (Dst := 0) (Dm := 1 / 3)
    (G := 1 / 2) (κ := 1) (p := 2) (n := 3) (r := 1 / 4) (γ := 1 / 4) (m := 1) (c' := 11)
    (δs := δs) (d := 1) le_rfl hc' rfl le_rfl (by norm_num) one_pos one_pos (by norm_num)
    one_pos hKpos le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by norm_num) hn1 hn2 MeasurableSet.univ MeasurableSet.univ (fun _ => MeasurableSet.univ)
    one_pos (fun _ => rfl) (by rw [hzero]; exact aestronglyMeasurable_const)
    (by rw [hzero2]; exact aestronglyMeasurable_const) (fun _ _ _ _ => by simp)
    (fun s hs => absurd (mem_univ s) hs) (fun _ _ _ => by simp; positivity) (fun _ _ => by simp)
    one_pos one_pos (by norm_num) hlinv hcover (fun ω hω => ⟨0, by rw [hω]; simp; positivity⟩)
    (fun _ _ _ _ _ _ => by simp only [sub_self, norm_zero]; positivity)
    (fun _ _ _ => by simp only [sub_self, norm_zero]; positivity)
    (by rw [compl_univ, measureReal_empty]; linarith)
    (fun _ => by rw [compl_univ, measureReal_empty]; positivity)
    (by rw [compl_univ, measureReal_empty]; linarith)
  exact ⟨δs, h.1, h.2.1⟩

end Sanity

end BilevelNTK
