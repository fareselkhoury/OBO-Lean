/-
# Theorem C.5 and Theorem 2.4: projected mini-batch biased SGD

Convergence of projected stochastic gradient descent with biased gradient estimates
(Appendix C.3).

* `one_step_pathwise`: the deterministic core of Lemma C.4 (inequalities (11)–(19)), valid for
  every realization of the stochastic gradient.
* `integral_inner_sub_condExp`: a fresh mini-batch gives zero-mean noise,
  `E⟨ξ_k, u_k - ω_k⟩ = 0`.
* `SGDRun`: a run of the algorithm, with the bias and variance bounds it must satisfy.

Main results
* `theorem_C5`, `theorem_C5_paper`: Theorem C.5.
* `theorem_2_4`: Theorem 2.4 (the case `λ = 1/(2L)` plus the gradient-mapping comparison).
* `corollary_C6`: Corollary C.6 (balanced stepsize).
-/
import BilevelNTK.Basic
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open scoped RealInnerProductSpace
open Set MeasureTheory Filter

noncomputable section

namespace BilevelNTK

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Pathwise

variable {Ω U : Set E} {F : E → ℝ} {gradF : E → E} {L : ℝ}

/-- **Lemma C.4, pathwise form.** Let `ω ∈ Ω`, let `g` be any realization of the hypergradient
estimator `∇̂F(ω)`, `v` its conditional mean `∇̃F(ω)`, `b = v - ∇F(ω)` the bias and `ξ = g - v`
the noise, `ω⁺ = Π_Ω(ω - η g)` and `u = prox_{λF}(ω)`. If `0 < η ≤ 1/(2L)` and `0 < λ < 1/L`:

`F_λ(ω⁺) ≤ F_λ(ω) - (3η/4)(1-λL)‖∇F_λ(ω)‖² + η(1/(1-λL) + 2η/λ)‖b‖² + (2η²/λ)‖ξ‖²
           + (η/λ)⟪ξ, u - ω⟫ + (η/λ)(F(ω) - F(ω⁺))`.

Taking the conditional expectation `E_k` kills the term `⟪ξ, u - ω⟫` (since `u - ω` is
`𝓕_k`-measurable and `E_k ξ = 0`), which yields exactly the statement of Lemma C.4. -/
theorem one_step_pathwise (hΩ : FeasibleSet Ω) (hΩU : Ω ⊆ U) (hS : LSmoothOn F gradF U L)
    (hL : 0 < L) {lam η : ℝ} (hlam : 0 < lam) (hlamL : lam * L < 1) (hη : 0 < η)
    (hηL : η ≤ 1 / (2 * L)) {ω : E} (hω : ω ∈ Ω) (g v : E) :
    moreau Ω F lam (proj Ω (ω - η • g))
      ≤ moreau Ω F lam ω - 3 * η / 4 * (1 - lam * L) * ‖moreauGrad Ω F lam ω‖ ^ 2
        + η * (1 / (1 - lam * L) + 2 * η / lam) * ‖v - gradF ω‖ ^ 2
        + 2 * η ^ 2 / lam * ‖g - v‖ ^ 2
        + η / lam * ⟪g - v, prox Ω F lam ω - ω⟫
        + η / lam * (F ω - F (proj Ω (ω - η • g))) := by
  have hF : ContinuousOn F Ω := hS.continuousOn.mono hΩU
  set ωp := proj Ω (ω - η • g) with hωp
  set u := prox Ω F lam ω with hu_def
  set b := v - gradF ω with hb
  set ξ := g - v with hξ
  set Δ := ωp - ω with hΔ
  have hu : u ∈ Ω := prox_mem hΩ hF lam ω
  have hωpΩ : ωp ∈ Ω := hΩ.proj_mem _
  set A := ‖Δ‖ ^ 2
  set D := ‖u - ω‖ ^ 2
  have hk : 0 < lam⁻¹ - L := by
    have h1 : L < 1 / lam := (lt_div_iff₀' hlam).2 (by linarith)
    rw [one_div] at h1
    linarith
  -- Step 1: inequality (12)
  have h11 := hΩ.three_point ω g (η := η) hu
  rw [← hωp] at h11
  have h12a := moreau_le hΩ hF lam ωp hu
  have h12b : moreau Ω F lam ω = F u + D / (2 * lam) := rfl
  have h12 : moreau Ω F lam ωp ≤ moreau Ω F lam ω - A / (2 * lam)
      + η / lam * ⟪g, u - ωp⟫ := by
    have h2l : 0 < 2 * lam := by positivity
    have : ‖u - ωp‖ ^ 2 / (2 * lam) ≤ (D - A + 2 * η * ⟪g, u - ωp⟫) / (2 * lam) :=
      div_le_div_of_nonneg_right (by simpa [D, A, hΔ] using h11) h2l.le
    rw [h12b]
    have e : (D - A + 2 * η * ⟪g, u - ωp⟫) / (2 * lam)
        = D / (2 * lam) - A / (2 * lam) + η / lam * ⟪g, u - ωp⟫ := by field_simp; try ring
    linarith
  -- decomposition of `⟪g, u - ω⁺⟫`
  have hI : ⟪g, u - ωp⟫ = ⟪gradF ω, u - ω⟫ + ⟪b, u - ω⟫ + ⟪ξ, u - ω⟫
      - ⟪gradF ω, Δ⟫ - ⟪b, Δ⟫ - ⟪ξ, Δ⟫ := by
    have hg : g = gradF ω + b + ξ := by simp [hb, hξ]
    have hd : u - ωp = (u - ω) - Δ := by simp [hΔ]
    rw [hd, hg]
    simp only [inner_add_left, inner_sub_right]
    ring
  -- smoothness: `-⟪∇F ω, Δ⟫ ≤ F ω - F ω⁺ + (L/2) ‖Δ‖²`
  have hdesc := hS.descent_upper (hΩU hω) (hΩU hωpΩ)
  -- Young with parameter `4η`
  have hyb : -⟪b, Δ⟫ ≤ 2 * η * ‖b‖ ^ 2 + 1 / (8 * η) * A := by
    have := inner_le_young b (-Δ) (by positivity : (0 : ℝ) < 4 * η)
    rw [inner_neg_right, norm_neg] at this
    have e1 : 4 * η / 2 = 2 * η := by ring
    have e2 : 1 / (2 * (4 * η)) = 1 / (8 * η) := by ring
    rw [e1, e2] at this
    exact this
  have hyx : -⟪ξ, Δ⟫ ≤ 2 * η * ‖ξ‖ ^ 2 + 1 / (8 * η) * A := by
    have := inner_le_young ξ (-Δ) (by positivity : (0 : ℝ) < 4 * η)
    rw [inner_neg_right, norm_neg] at this
    have e1 : 4 * η / 2 = 2 * η := by ring
    have e2 : 1 / (2 * (4 * η)) = 1 / (8 * η) := by ring
    rw [e1, e2] at this
    exact this
  -- Step 2: inequality (19)
  have h16 := hS.descent_lower (hΩU hω) (hΩU hu)
  have h18 := prox_decrease hΩ hΩU hS hlam hω
  rw [← hu_def] at h18
  have h17 : ⟪b, u - ω⟫ ≤ 1 / (lam⁻¹ - L) * ‖b‖ ^ 2 + (lam⁻¹ - L) / 4 * D := by
    have := inner_le_young b (u - ω) (by positivity : (0 : ℝ) < 2 / (lam⁻¹ - L))
    have e1 : 2 / (lam⁻¹ - L) / 2 = 1 / (lam⁻¹ - L) := by ring
    have e2 : 1 / (2 * (2 / (lam⁻¹ - L))) = (lam⁻¹ - L) / 4 := by field_simp; try ring
    rw [e1, e2] at this
    exact this
  have h19 : ⟪gradF ω, u - ω⟫ + ⟪b, u - ω⟫
      ≤ -(3 / 4) * (lam⁻¹ - L) * D + 1 / (lam⁻¹ - L) * ‖b‖ ^ 2 := by
    simp only [D] at h17 ⊢
    nlinarith
  -- Step 3: assemble
  have hIb : ⟪g, u - ωp⟫ ≤ (-(3 / 4) * (lam⁻¹ - L) * D + 1 / (lam⁻¹ - L) * ‖b‖ ^ 2)
      + ⟪ξ, u - ω⟫ + (F ω - F ωp + L / 2 * A) + (2 * η * ‖b‖ ^ 2 + 1 / (8 * η) * A)
      + (2 * η * ‖ξ‖ ^ 2 + 1 / (8 * η) * A) := by
    rw [hI]
    have : -⟪gradF ω, Δ⟫ ≤ F ω - F ωp + L / 2 * A := by
      simp only [A, hΔ]; linarith
    linarith
  have hc : 0 ≤ η / lam := by positivity
  have hmul := mul_le_mul_of_nonneg_left hIb hc
  -- the coefficient of `‖Δ‖²` is nonpositive
  have hA : -(A / (2 * lam)) + η / lam * (L / 2 * A + 1 / (8 * η) * A + 1 / (8 * η) * A)
      = A / lam * (η * L / 2 - 1 / 4) := by
    field_simp; try ring
  have hAneg : A / lam * (η * L / 2 - 1 / 4) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    have : η * L ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right hηL hL.le
      rw [show 1 / (2 * L) * L = 1 / 2 by field_simp] at this
      exact this
    linarith
  have hD : η / lam * (-(3 / 4) * (lam⁻¹ - L) * D)
      = -(3 * η / 4 * (1 - lam * L) * ‖moreauGrad Ω F lam ω‖ ^ 2) := by
    have : D = lam ^ 2 * ‖moreauGrad Ω F lam ω‖ ^ 2 := norm_prox_sub_sq lam hlam ω
    rw [this]; field_simp; try ring
  have hB : η / lam * (1 / (lam⁻¹ - L) * ‖b‖ ^ 2) = η * (1 / (1 - lam * L)) * ‖b‖ ^ 2 := by
    have h1 : 1 - lam * L ≠ 0 := by linarith
    have h2 : lam⁻¹ - L ≠ 0 := hk.ne'
    field_simp
  have hfinal : moreau Ω F lam ωp ≤ moreau Ω F lam ω
      + A / lam * (η * L / 2 - 1 / 4)
      - 3 * η / 4 * (1 - lam * L) * ‖moreauGrad Ω F lam ω‖ ^ 2
      + η * (1 / (1 - lam * L)) * ‖b‖ ^ 2 + η / lam * (2 * η * ‖b‖ ^ 2)
      + η / lam * (2 * η * ‖ξ‖ ^ 2)
      + η / lam * ⟪ξ, u - ω⟫ + η / lam * (F ω - F ωp) := by
    linarith [hmul, hA, hD, hB, h12]
  have e1 : η / lam * (2 * η * ‖b‖ ^ 2) = 2 * η ^ 2 / lam * ‖b‖ ^ 2 := by ring
  have e2 : η / lam * (2 * η * ‖ξ‖ ^ 2) = 2 * η ^ 2 / lam * ‖ξ‖ ^ 2 := by ring
  have e3 : η * (1 / (1 - lam * L) + 2 * η / lam) * ‖b‖ ^ 2
      = η * (1 / (1 - lam * L)) * ‖b‖ ^ 2 + 2 * η ^ 2 / lam * ‖b‖ ^ 2 := by ring
  rw [e3]
  linarith

end Pathwise

/-! ## Zero-mean noise: conditional expectations and inner products -/

section CondExp

variable {Ωp : Type*} {m m0 : MeasurableSpace Ωp} {μ : Measure Ωp}

/-- Conditional expectation commutes with continuous linear maps. -/
theorem condExp_clm {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
    [CompleteSpace E] (T : E →L[ℝ] F') (hm : m ≤ m0) [SigmaFinite (μ.trim hm)] {X : Ωp → E}
    (hX : Integrable X μ) :
    μ[fun s => T (X s)|m] =ᵐ[μ] fun s => T ((μ[X|m]) s) := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (T.integrable_comp hX) ?_ ?_ ?_).symm
  · intro s _ _
    exact (T.integrable_comp integrable_condExp).integrableOn
  · intro s hs _
    rw [T.integral_comp_comm integrable_condExp.integrableOn,
      T.integral_comp_comm hX.integrableOn, setIntegral_condExp hm hX hs]
  · exact (T.continuous.comp_stronglyMeasurable stronglyMeasurable_condExp).aestronglyMeasurable

/-- If `Y` is `m`-measurable and bounded, then `E⟪X, Y⟫ = E⟪E[X|m], Y⟫`. -/
theorem integral_inner_condExp [FiniteDimensional ℝ E] (hm : m ≤ m0) [IsFiniteMeasure μ]
    {X Y : Ωp → E} (hX : Integrable X μ) (hY : StronglyMeasurable[m] Y) {C : ℝ}
    (hYb : ∀ s, ‖Y s‖ ≤ C) :
    ∫ s, ⟪X s, Y s⟫ ∂μ = ∫ s, ⟪(μ[X|m]) s, Y s⟫ ∂μ := by
  haveI : SigmaFinite (μ.trim hm) := inferInstance
  set b := stdOrthonormalBasis ℝ E
  have hexp : ∀ Z : Ωp → E, (fun s => ⟪Z s, Y s⟫)
      = fun s => ∑ i, ⟪b i, Y s⟫ * ⟪b i, Z s⟫ := by
    intro Z; funext s
    rw [← b.sum_inner_mul_inner (Z s) (Y s)]
    congr 1; funext i; rw [real_inner_comm (b i) (Z s)]; ring
  rw [hexp X, hexp (μ[X|m])]
  have hYi : ∀ i, StronglyMeasurable[m] (fun s => ⟪b i, Y s⟫) := fun i =>
    (continuous_const.inner continuous_id).comp_stronglyMeasurable hY
  have hYib : ∀ i s, ‖⟪b i, Y s⟫‖ ≤ C := by
    intro i s
    calc ‖⟪b i, Y s⟫‖ ≤ ‖b i‖ * ‖Y s‖ := norm_inner_le_norm _ _
      _ = ‖Y s‖ := by rw [b.orthonormal.1 i, one_mul]
      _ ≤ C := hYb s
  have hXi : ∀ i, Integrable (fun s => ⟪b i, X s⟫) μ := fun i =>
    (innerSL ℝ (b i)).integrable_comp hX
  have hint : ∀ i, Integrable (fun s => ⟪b i, Y s⟫ * ⟪b i, X s⟫) μ := fun i =>
    (hXi i).bdd_mul' ((hYi i).mono hm).aestronglyMeasurable (Eventually.of_forall (hYib i))
  have hint' : ∀ i, Integrable (fun s => ⟪b i, Y s⟫ * ⟪b i, (μ[X|m]) s⟫) μ := fun i =>
    ((innerSL ℝ (b i)).integrable_comp integrable_condExp).bdd_mul'
      ((hYi i).mono hm).aestronglyMeasurable (Eventually.of_forall (hYib i))
  rw [integral_finset_sum _ (fun i _ => hint i), integral_finset_sum _ (fun i _ => hint' i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- `∫ y f = ∫ E[y f | m] = ∫ y E[f | m] = ∫ y ⟪b i, E[X|m]⟫`
  have h1 : μ[(fun s => ⟪b i, Y s⟫) * (fun s => ⟪b i, X s⟫)|m]
      =ᵐ[μ] (fun s => ⟪b i, Y s⟫) * μ[fun s => ⟪b i, X s⟫|m] :=
    condExp_stronglyMeasurable_mul_of_bound hm (hYi i) (hXi i) C
      (Eventually.of_forall (hYib i))
  have h2 : μ[fun s => ⟪b i, X s⟫|m] =ᵐ[μ] fun s => ⟪b i, (μ[X|m]) s⟫ := by
    have := condExp_clm (μ := μ) (innerSL ℝ (b i)) hm hX
    simpa [innerSL_apply_coe] using this
  calc ∫ s, ⟪b i, Y s⟫ * ⟪b i, X s⟫ ∂μ
      = ∫ s, (μ[(fun s => ⟪b i, Y s⟫) * (fun s => ⟪b i, X s⟫)|m]) s ∂μ :=
        (integral_condExp hm).symm
    _ = ∫ s, ((fun s => ⟪b i, Y s⟫) * μ[fun s => ⟪b i, X s⟫|m]) s ∂μ := integral_congr_ae h1
    _ = ∫ s, ⟪b i, Y s⟫ * ⟪b i, (μ[X|m]) s⟫ ∂μ := by
        apply integral_congr_ae
        filter_upwards [h2] with s hs
        simp [hs]

/-- **Zero-mean noise.** If `v =ᵐ E[g | m]` and `Y` is `m`-measurable and bounded, then
`E⟪g - v, Y⟫ = 0`. -/
theorem integral_inner_sub_condExp [FiniteDimensional ℝ E] (hm : m ≤ m0) [IsFiniteMeasure μ]
    {g v Y : Ωp → E} (hg : Integrable g μ) (hv : v =ᵐ[μ] μ[g|m])
    (hY : StronglyMeasurable[m] Y) {C : ℝ} (hYb : ∀ s, ‖Y s‖ ≤ C) :
    ∫ s, ⟪g s - v s, Y s⟫ ∂μ = 0 := by
  have hvint : Integrable v μ := integrable_condExp.congr hv.symm
  have hYm : AEStronglyMeasurable Y μ := (hY.mono hm).aestronglyMeasurable
  have hi1 : Integrable (fun s => ⟪g s, Y s⟫) μ := by
    refine Integrable.mono' (hg.norm.mul_const C) (hg.aestronglyMeasurable.inner hYm) ?_
    refine Eventually.of_forall fun s => ?_
    calc ‖⟪g s, Y s⟫‖ ≤ ‖g s‖ * ‖Y s‖ := norm_inner_le_norm _ _
      _ ≤ ‖g s‖ * C := by gcongr; exact hYb s
  have hi2 : Integrable (fun s => ⟪v s, Y s⟫) μ := by
    refine Integrable.mono' (hvint.norm.mul_const C) (hvint.aestronglyMeasurable.inner hYm) ?_
    refine Eventually.of_forall fun s => ?_
    calc ‖⟪v s, Y s⟫‖ ≤ ‖v s‖ * ‖Y s‖ := norm_inner_le_norm _ _
      _ ≤ ‖v s‖ * C := by gcongr; exact hYb s
  simp_rw [inner_sub_left]
  rw [integral_sub hi1 hi2, integral_inner_condExp hm hg hY hYb]
  rw [sub_eq_zero]
  apply integral_congr_ae
  filter_upwards [hv] with s hs
  rw [hs]

end CondExp

/-! ## Theorem C.5 -/

section TheoremC5

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {Ω U : Set E} {F : E → ℝ} {gradF : E → E} {L : ℝ}
variable {Ωp : Type*} {m0 : MeasurableSpace Ωp} {μ : Measure Ωp} [IsProbabilityMeasure μ]

/-- Hypotheses describing a run of **Algorithm 1** (projected mini-batch biased SGD), in the
abstract form used by the proof of Theorem C.5:

* `w k` is the `k`-th iterate, `g k = ∇̂F(ω_k)` the plug-in estimator (4), and
  `v k = ∇̃F(ω_k) = E[∇̂F(ω_k) | 𝓕_k]` its conditional mean (Lemma C.1);
* the iterates are adapted to the history filtration `𝓕` and follow
  `ω_{k+1} = Π_Ω(ω_k - η ∇̂F(ω_k))` from a deterministic `ω₀ ∈ Ω`;
* `bias` and `var` are the bounds on `E‖b_k‖²` and `E‖ξ_k‖²` provided by
  Lemma C.2 (`bias = 2G²(e_h + e_b)`) and Lemma C.3 (`var = (2G²/n_g)((D+B)² + 2(e_h+e_b))`). -/
structure SGDRun (Ω : Set E) (gradF : E → E) (η : ℝ) (ω₀ : E) (μ : Measure Ωp)
    (ℱ : Filtration ℕ m0) (w g v : ℕ → Ωp → E) (bias var : ℝ) : Prop where
  init : ∀ s, w 0 s = ω₀
  step : ∀ k s, w (k + 1) s = proj Ω (w k s - η • g k s)
  adapted : ∀ k, StronglyMeasurable[ℱ k] (w k)
  g_int : ∀ k, Integrable (g k) μ
  cond_mean : ∀ k, v k =ᵐ[μ] μ[g k|ℱ k]
  bias_int : ∀ k, Integrable (fun s => ‖v k s - gradF (w k s)‖ ^ 2) μ
  var_int : ∀ k, Integrable (fun s => ‖g k s - v k s‖ ^ 2) μ
  bias_le : ∀ k, ∫ s, ‖v k s - gradF (w k s)‖ ^ 2 ∂μ ≤ bias
  var_le : ∀ k, ∫ s, ‖g k s - v k s‖ ^ 2 ∂μ ≤ var

omit [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem SGDRun.mem {η : ℝ} {ω₀ : E} {ℱ : Filtration ℕ m0} {w g v : ℕ → Ωp → E}
    {bias var : ℝ} (hΩ : FeasibleSet Ω) (hω₀ : ω₀ ∈ Ω)
    (h : SGDRun Ω gradF η ω₀ μ ℱ w g v bias var) (k : ℕ) (s : Ωp) : w k s ∈ Ω := by
  cases k with
  | zero => rw [h.init]; exact hω₀
  | succ k => rw [h.step]; exact hΩ.proj_mem _

/-- A continuous function on a compact set composed with an `Ω`-valued measurable map is
integrable. -/
theorem integrable_comp_of_mem {f : E → ℝ} (hΩ : FeasibleSet Ω) (hf : Continuous f)
    {W : Ωp → E} (hW : Measurable W) (hWΩ : ∀ s, W s ∈ Ω) : Integrable (fun s => f (W s)) μ := by
  obtain ⟨C, hC⟩ := hΩ.compact.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound (C := C) (hf.comp_aestronglyMeasurable hW.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun s => hC _ (hWΩ s)

/-- **Theorem C.5** (convergence guarantee of projected mini-batch biased SGD). For
`0 < η ≤ 1/(2L)`, `λ ∈ (0, 1/L)`, `K ≥ 1` and any lower bound `F⋆` of `F` on `Ω`
(e.g. `F⋆ = min_Ω F`), with `ΔF = F(ω₀) - F⋆`:

`(1/K) Σ_{k<K} E‖∇F_λ(ω_k)‖² ≤ 4/(3(1-λL)) · [ (1/η + 1/λ) ΔF/K
                                  + (1/(1-λL) + 2η/λ) · bias + (2η/λ) · var ]`,

which is the bound of the paper once `bias = 2G²(e_h+e_b)` (Lemma C.2) and
`var = (2G²/n_g)((D+B)² + 2(e_h+e_b))` (Lemma C.3) are substituted (see `theorem_C5_paper`). -/
theorem theorem_C5 (hΩ : FeasibleSet Ω) (hΩU : Ω ⊆ U) (hS : LSmoothOn F gradF U L)
    (hL : 0 < L) {lam η : ℝ} (hlam : 0 < lam) (hlamL : lam * L < 1) (hη : 0 < η)
    (hηL : η ≤ 1 / (2 * L)) {ω₀ : E} (hω₀ : ω₀ ∈ Ω) {Fstar : ℝ}
    (hFstar : ∀ y ∈ Ω, Fstar ≤ F y) {ℱ : Filtration ℕ m0} {w g v : ℕ → Ωp → E}
    {bias var : ℝ} (hrun : SGDRun Ω gradF η ω₀ μ ℱ w g v bias var) {K : ℕ} (hK : 0 < K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∫ s, ‖moreauGrad Ω F lam (w k s)‖ ^ 2 ∂μ
      ≤ 4 / (3 * (1 - lam * L)) * ((1 / η + 1 / lam) * (F ω₀ - Fstar) / K
          + (1 / (1 - lam * L) + 2 * η / lam) * bias + 2 * η / lam * var) := by
  have hF : ContinuousOn F Ω := hS.continuousOn.mono hΩU
  have hmem := hrun.mem hΩ hω₀
  have hwm : ∀ k, Measurable (w k) := fun k => ((hrun.adapted k).mono (ℱ.le k)).measurable
  -- continuity of the relevant maps
  have hprox : Continuous (prox Ω F lam) := continuous_prox hΩ hΩU hS hlam hlamL
  have hFp : Continuous fun x => F (proj Ω x) :=
    hF.comp_continuous hΩ.continuous_proj (fun x => hΩ.proj_mem x)
  have hFprox : Continuous fun x => F (prox Ω F lam x) := by
    have : (fun x => F (prox Ω F lam x)) = fun x => F (proj Ω (prox Ω F lam x)) := by
      funext x; rw [hΩ.proj_of_mem (prox_mem hΩ hF lam x)]
    rw [this]; exact hFp.comp hprox
  have hmor : Continuous (moreau Ω F lam) := by
    unfold moreau
    exact hFprox.add (((hprox.sub continuous_id).norm.pow 2).div_const _)
  have hmg : Continuous fun x => ‖moreauGrad Ω F lam x‖ ^ 2 := by
    unfold moreauGrad
    exact ((continuous_const.smul (continuous_id.sub hprox)).norm).pow 2
  -- integrability of the bounded terms
  have iM : ∀ k, Integrable (fun s => moreau Ω F lam (w k s)) μ := fun k =>
    integrable_comp_of_mem hΩ hmor (hwm k) (hmem k)
  have iF : ∀ k, Integrable (fun s => F (w k s)) μ := fun k => by
    have := integrable_comp_of_mem (μ := μ) hΩ hFp (hwm k) (hmem k)
    refine this.congr (Eventually.of_forall fun s => ?_)
    simp [hΩ.proj_of_mem (hmem k s)]
  have iG : ∀ k, Integrable (fun s => ‖moreauGrad Ω F lam (w k s)‖ ^ 2) μ := fun k =>
    integrable_comp_of_mem hΩ hmg (hwm k) (hmem k)
  -- the noise term has zero mean
  obtain ⟨C, hC⟩ : ∃ C, ∀ x ∈ Ω, ‖prox Ω F lam x - x‖ ≤ C :=
    hΩ.compact.exists_bound_of_continuousOn (hprox.sub continuous_id).continuousOn
  have hY : ∀ k, StronglyMeasurable[ℱ k] (fun s => prox Ω F lam (w k s) - w k s) := fun k =>
    (hprox.comp_stronglyMeasurable (hrun.adapted k)).sub (hrun.adapted k)
  have hzero : ∀ k, ∫ s, ⟪g k s - v k s, prox Ω F lam (w k s) - w k s⟫ ∂μ = 0 := fun k =>
    integral_inner_sub_condExp (ℱ.le k) (hrun.g_int k) (hrun.cond_mean k) (hY k)
      (fun s => hC _ (hmem k s))
  have iZ : ∀ k, Integrable (fun s => ⟪g k s - v k s, prox Ω F lam (w k s) - w k s⟫) μ := by
    intro k
    have hvint : Integrable (v k) μ := integrable_condExp.congr (hrun.cond_mean k).symm
    have hξ : Integrable (fun s => g k s - v k s) μ := (hrun.g_int k).sub hvint
    refine Integrable.mono' (hξ.norm.mul_const C)
      (hξ.aestronglyMeasurable.inner ((hY k).mono (ℱ.le k)).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun s => ?_
    calc ‖⟪g k s - v k s, prox Ω F lam (w k s) - w k s⟫‖
        ≤ ‖g k s - v k s‖ * ‖prox Ω F lam (w k s) - w k s‖ := norm_inner_le_norm _ _
      _ ≤ ‖g k s - v k s‖ * C := by gcongr; exact hC _ (hmem k s)
  -- Step: integrate the pathwise one-step inequality
  set a : ℕ → ℝ := fun k => ∫ s, moreau Ω F lam (w k s) ∂μ
  set f : ℕ → ℝ := fun k => ∫ s, F (w k s) ∂μ
  set G2 : ℕ → ℝ := fun k => ∫ s, ‖moreauGrad Ω F lam (w k s)‖ ^ 2 ∂μ
  have ha_def : ∀ k, a k = ∫ s, moreau Ω F lam (w k s) ∂μ := fun k => rfl
  have hf_def : ∀ k, f k = ∫ s, F (w k s) ∂μ := fun k => rfl
  have hG2_def : ∀ k, G2 k = ∫ s, ‖moreauGrad Ω F lam (w k s)‖ ^ 2 ∂μ := fun k => rfl
  set cB : ℝ := η * (1 / (1 - lam * L) + 2 * η / lam)
  set cV : ℝ := 2 * η ^ 2 / lam
  set cD : ℝ := 3 * η / 4 * (1 - lam * L)
  have hstep : ∀ k, a (k + 1) ≤ a k - cD * G2 k + cB * bias + cV * var
      + η / lam * (f k - f (k + 1)) := by
    intro k
    have hpath : ∀ s, moreau Ω F lam (w (k + 1) s) ≤ moreau Ω F lam (w k s)
        - cD * ‖moreauGrad Ω F lam (w k s)‖ ^ 2
        + cB * ‖v k s - gradF (w k s)‖ ^ 2 + cV * ‖g k s - v k s‖ ^ 2
        + η / lam * ⟪g k s - v k s, prox Ω F lam (w k s) - w k s⟫
        + η / lam * (F (w k s) - F (w (k + 1) s)) := by
      intro s
      rw [hrun.step k s]
      exact one_step_pathwise hΩ hΩU hS hL hlam hlamL hη hηL (hmem k s) (g k s) (v k s)
    set c := η / lam
    have i1 : Integrable (fun s => moreau Ω F lam (w k s)
        - cD * ‖moreauGrad Ω F lam (w k s)‖ ^ 2) μ := (iM k).sub ((iG k).const_mul cD)
    have i2 : Integrable (fun s => moreau Ω F lam (w k s)
        - cD * ‖moreauGrad Ω F lam (w k s)‖ ^ 2 + cB * ‖v k s - gradF (w k s)‖ ^ 2) μ :=
      i1.add ((hrun.bias_int k).const_mul cB)
    have i3 : Integrable (fun s => moreau Ω F lam (w k s)
        - cD * ‖moreauGrad Ω F lam (w k s)‖ ^ 2 + cB * ‖v k s - gradF (w k s)‖ ^ 2
        + cV * ‖g k s - v k s‖ ^ 2) μ := i2.add ((hrun.var_int k).const_mul cV)
    have i4 : Integrable (fun s => moreau Ω F lam (w k s)
        - cD * ‖moreauGrad Ω F lam (w k s)‖ ^ 2 + cB * ‖v k s - gradF (w k s)‖ ^ 2
        + cV * ‖g k s - v k s‖ ^ 2 + c * ⟪g k s - v k s, prox Ω F lam (w k s) - w k s⟫) μ :=
      i3.add ((iZ k).const_mul c)
    have i5 : Integrable (fun s => c * (F (w k s) - F (w (k + 1) s))) μ :=
      ((iF k).sub (iF (k + 1))).const_mul c
    have i6 : Integrable (fun s => F (w k s) - F (w (k + 1) s)) μ := (iF k).sub (iF (k + 1))
    have hint : ∫ s, moreau Ω F lam (w (k + 1) s) ∂μ ≤ ∫ s, (moreau Ω F lam (w k s)
        - cD * ‖moreauGrad Ω F lam (w k s)‖ ^ 2 + cB * ‖v k s - gradF (w k s)‖ ^ 2
        + cV * ‖g k s - v k s‖ ^ 2 + c * ⟪g k s - v k s, prox Ω F lam (w k s) - w k s⟫
        + c * (F (w k s) - F (w (k + 1) s))) ∂μ := integral_mono (iM (k + 1)) (i4.add i5) hpath
    rw [integral_add i4 i5, integral_add i3 ((iZ k).const_mul c),
      integral_add i2 ((hrun.var_int k).const_mul cV),
      integral_add i1 ((hrun.bias_int k).const_mul cB),
      integral_sub (iM k) ((iG k).const_mul cD),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_sub (iF k) (iF (k + 1)), hzero k] at hint
    have hb := hrun.bias_le k
    have hv := hrun.var_le k
    have hcB : 0 ≤ cB := by
      have : 0 < 1 - lam * L := by linarith
      positivity
    have hcV : 0 ≤ cV := by positivity
    have := mul_le_mul_of_nonneg_left hb hcB
    have := mul_le_mul_of_nonneg_left hv hcV
    rw [ha_def, ha_def, hf_def, hf_def, hG2_def]
    linarith
  -- telescoping
  have htel' : ∀ N : ℕ, cD * ∑ k ∈ Finset.range N, G2 k ≤ (a 0 - a N) + η / lam * (f 0 - f N)
      + N * (cB * bias + cV * var) := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      have := hstep n
      push_cast
      linarith
  have htel := htel' K
  -- boundary terms
  have ha0 : a 0 ≤ F ω₀ := by
    have e : (fun s => moreau Ω F lam (w 0 s)) = fun _ => moreau Ω F lam ω₀ :=
      funext fun s => by rw [hrun.init]
    show ∫ s, moreau Ω F lam (w 0 s) ∂μ ≤ F ω₀
    rw [e, integral_const]; simp [moreau_le_self hΩ hF lam hω₀]
  have haK : Fstar ≤ a K := by
    have : ∫ _s, Fstar ∂μ ≤ a K :=
      integral_mono (integrable_const _) (iM K) (fun s => le_moreau hΩ hF hlam _ hFstar)
    simpa using this
  have hf0 : f 0 = F ω₀ := by
    have e : (fun s => F (w 0 s)) = fun _ => F ω₀ := funext fun s => by rw [hrun.init]
    show ∫ s, F (w 0 s) ∂μ = F ω₀
    rw [e, integral_const]; simp
  have hfK : Fstar ≤ f K := by
    have : ∫ _s, Fstar ∂μ ≤ f K :=
      integral_mono (integrable_const _) (iF K) (fun s => hFstar _ (hmem K s))
    simpa using this
  have hbd : (a 0 - a K) + η / lam * (f 0 - f K) ≤ (1 + η / lam) * (F ω₀ - Fstar) := by
    have : η / lam * (f 0 - f K) ≤ η / lam * (F ω₀ - Fstar) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); rw [hf0]; linarith
    nlinarith
  -- divide by `cD * K`
  have hcD : 0 < cD := by
    have : 0 < 1 - lam * L := by linarith
    positivity
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hsum : ∑ k ∈ Finset.range K, G2 k ≤ ((1 + η / lam) * (F ω₀ - Fstar)
      + K * (cB * bias + cV * var)) / cD := by
    rw [le_div_iff₀ hcD]; linarith
  have h1lL : 0 < 1 - lam * L := by linarith
  calc (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, G2 k
      ≤ (1 / (K : ℝ)) * (((1 + η / lam) * (F ω₀ - Fstar)
          + K * (cB * bias + cV * var)) / cD) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 4 / (3 * (1 - lam * L)) * ((1 / η + 1 / lam) * (F ω₀ - Fstar) / K
          + (1 / (1 - lam * L) + 2 * η / lam) * bias + 2 * η / lam * var) := by
        have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
        have hl0 : 1 - lam * L ≠ 0 := h1lL.ne'
        have hη0 : η ≠ 0 := hη.ne'
        have hlam0 : lam ≠ 0 := hlam.ne'
        simp only [cD, cB, cV]
        field_simp
        ring

/-- **Theorem C.5, as stated in the paper**: substituting the bias bound of Lemma C.2,
`E‖b_k‖² ≤ 2G²(e_h + e_b)`, and the variance bound of Lemma C.3,
`E‖ξ_k‖² ≤ (2G²/n_g)((D+B)² + 2(e_h+e_b))`. -/
theorem theorem_C5_paper (hΩ : FeasibleSet Ω) (hΩU : Ω ⊆ U) (hS : LSmoothOn F gradF U L)
    (hL : 0 < L) {lam η : ℝ} (hlam : 0 < lam) (hlamL : lam * L < 1) (hη : 0 < η)
    (hηL : η ≤ 1 / (2 * L)) {ω₀ : E} (hω₀ : ω₀ ∈ Ω) {Fstar : ℝ}
    (hFstar : ∀ y ∈ Ω, Fstar ≤ F y) {ℱ : Filtration ℕ m0} {w g v : ℕ → Ωp → E}
    {G D B eh eb : ℝ} {ng : ℕ} (hng : 0 < ng)
    (hrun : SGDRun Ω gradF η ω₀ μ ℱ w g v (2 * G ^ 2 * (eh + eb))
      (2 * G ^ 2 / ng * ((D + B) ^ 2 + 2 * (eh + eb)))) {K : ℕ} (hK : 0 < K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∫ s, ‖moreauGrad Ω F lam (w k s)‖ ^ 2 ∂μ
      ≤ 4 / (3 * (1 - lam * L)) * ((1 / η + 1 / lam) * (F ω₀ - Fstar) / K
          + 2 * G ^ 2 * (1 / (1 - lam * L) + 2 * η / lam) * (eh + eb)
          + 4 * G ^ 2 * η / (lam * ng) * ((D + B) ^ 2 + 2 * (eh + eb))) := by
  have := theorem_C5 hΩ hΩU hS hL hlam hlamL hη hηL hω₀ hFstar hrun hK
  have hng0 : (ng : ℝ) ≠ 0 := by exact_mod_cast hng.ne'
  have hlam0 : lam ≠ 0 := hlam.ne'
  convert this using 3 <;> ring

/-- **Theorem 2.4** (convergence guarantee of projected mini-batch biased SGD, gradient-mapping
form). For `0 < η ≤ 1/(2L)` and every `K ≥ 1`,

`(1/K) Σ_{k<K} E‖G_{1/L}(ω_k)‖² ≤ c [ ΔF/(ηK) + 4G²(e_h + e_b)
                                      + (4LG²η/n_g)((D+B)² + 2(e_h + e_b)) ]`

with `c = 18 + 12√2`. Here `bias`/`var` are assumed to satisfy the bounds of Lemmas C.2/C.3
(as in `theorem_C5_paper`), and `e_h, e_b ≥ 0`. -/
theorem theorem_2_4 (hΩ : FeasibleSet Ω) (hΩU : Ω ⊆ U) (hS : LSmoothOn F gradF U L)
    (hL : 0 < L) {η : ℝ} (hη : 0 < η) (hηL : η ≤ 1 / (2 * L)) {ω₀ : E} (hω₀ : ω₀ ∈ Ω)
    {Fstar : ℝ} (hFstar : ∀ y ∈ Ω, Fstar ≤ F y) {ℱ : Filtration ℕ m0} {w g v : ℕ → Ωp → E}
    {G D B eh eb : ℝ} (heh : 0 ≤ eh) (heb : 0 ≤ eb) {ng : ℕ} (hng : 0 < ng)
    (hrun : SGDRun Ω gradF η ω₀ μ ℱ w g v (2 * G ^ 2 * (eh + eb))
      (2 * G ^ 2 / ng * ((D + B) ^ 2 + 2 * (eh + eb)))) {K : ℕ} (hK : 0 < K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∫ s, ‖gradMap Ω gradF (1 / L) (w k s)‖ ^ 2 ∂μ
      ≤ (18 + 12 * Real.sqrt 2) * ((F ω₀ - Fstar) / (η * K) + 4 * G ^ 2 * (eh + eb)
          + 4 * L * G ^ 2 * η / ng * ((D + B) ^ 2 + 2 * (eh + eb))) := by
  have hF : ContinuousOn F Ω := hS.continuousOn.mono hΩU
  set lam : ℝ := 1 / (2 * L) with hlamdef
  have hlam : 0 < lam := by positivity
  have hlamL : lam * L < 1 := by rw [hlamdef]; field_simp; norm_num
  have hlamL' : lam * L = 1 / 2 := by rw [hlamdef]; field_simp
  have hmem := hrun.mem hΩ hω₀
  have hwm : ∀ k, Measurable (w k) := fun k => ((hrun.adapted k).mono (ℱ.le k)).measurable
  have hC5 := theorem_C5_paper hΩ hΩU hS hL hlam hlamL hη hηL hω₀ hFstar hng hrun hK
  -- `ΔF ≥ 0`
  have hΔ : 0 ≤ F ω₀ - Fstar := by linarith [hFstar ω₀ hω₀]
  set c0 : ℝ := 9 / 4 * (3 / 2 + Real.sqrt 2)
  have hc0 : 0 ≤ c0 := by positivity
  -- pointwise comparison `‖G_{1/L}‖² ≤ c₀ ‖∇F_{1/(2L)}‖²`
  have hcmp : ∀ k s, ‖gradMap Ω gradF (1 / L) (w k s)‖ ^ 2
      ≤ c0 * ‖moreauGrad Ω F lam (w k s)‖ ^ 2 := fun k s =>
    gradMap_sq_le_moreauGrad_sq hΩ hΩU hS hL (hmem k s)
  have hprox : Continuous (prox Ω F lam) := continuous_prox hΩ hΩU hS hlam hlamL
  have hmg : Continuous fun x => ‖moreauGrad Ω F lam x‖ ^ 2 := by
    unfold moreauGrad
    exact ((continuous_const.smul (continuous_id.sub hprox)).norm).pow 2
  have iG : ∀ k, Integrable (fun s => ‖moreauGrad Ω F lam (w k s)‖ ^ 2) μ := fun k =>
    integrable_comp_of_mem hΩ hmg (hwm k) (hmem k)
  have hGm : ∀ k, AEStronglyMeasurable (fun s => ‖gradMap Ω gradF (1 / L) (w k s)‖ ^ 2) μ := by
    intro k
    -- bounded by an integrable function; measurability through the projection
    have hcontg : ContinuousOn gradF Ω := fun x hx =>
      (LipschitzOnWith.continuousOn (K := ⟨L, hS.nonneg⟩)
        (LipschitzOnWith.of_dist_le_mul fun a ha b hb => by
          simpa [dist_eq_norm] using hS.lip a (hΩU ha) b (hΩU hb))) x hx
    have hcg : Continuous fun x => gradF (proj Ω x) :=
      hcontg.comp_continuous hΩ.continuous_proj (fun x => hΩ.proj_mem x)
    have : (fun s => ‖gradMap Ω gradF (1 / L) (w k s)‖ ^ 2)
        = fun s => ‖(1 / L)⁻¹ • (w k s - proj Ω (w k s - (1 / L) • gradF (proj Ω (w k s))))‖ ^ 2 := by
      funext s; simp only [gradMap, hΩ.proj_of_mem (hmem k s)]
    rw [this]
    exact ((((continuous_const.smul (continuous_id.sub (hΩ.continuous_proj.comp
      (continuous_id.sub (continuous_const.smul hcg))))).norm).pow 2).comp_aestronglyMeasurable
      (hwm k).aestronglyMeasurable)
  have hint : ∀ k, ∫ s, ‖gradMap Ω gradF (1 / L) (w k s)‖ ^ 2 ∂μ
      ≤ c0 * ∫ s, ‖moreauGrad Ω F lam (w k s)‖ ^ 2 ∂μ := by
    intro k
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (Eventually.of_forall fun s => sq_nonneg _)
      ((iG k).const_mul c0) (Eventually.of_forall (hcmp k))
  have hsum : ∑ k ∈ Finset.range K, ∫ s, ‖gradMap Ω gradF (1 / L) (w k s)‖ ^ 2 ∂μ
      ≤ c0 * ∑ k ∈ Finset.range K, ∫ s, ‖moreauGrad Ω F lam (w k s)‖ ^ 2 ∂μ := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hint k
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hngpos : (0 : ℝ) < ng := by exact_mod_cast hng
  -- simplify the right-hand side of Theorem C.5 at `λ = 1/(2L)`
  have hηL2 : η * L ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right hηL hL.le
    rwa [show 1 / (2 * L) * L = 1 / 2 by field_simp] at this
  have hrhs : 4 / (3 * (1 - lam * L)) * ((1 / η + 1 / lam) * (F ω₀ - Fstar) / K
          + 2 * G ^ 2 * (1 / (1 - lam * L) + 2 * η / lam) * (eh + eb)
          + 4 * G ^ 2 * η / (lam * ng) * ((D + B) ^ 2 + 2 * (eh + eb)))
      ≤ 16 / 3 * ((F ω₀ - Fstar) / (η * K) + 4 * G ^ 2 * (eh + eb)
          + 4 * L * G ^ 2 * η / ng * ((D + B) ^ 2 + 2 * (eh + eb))) := by
    rw [hlamL']
    have h1 : (1 / η + 1 / lam) * (F ω₀ - Fstar) / K ≤ 2 * ((F ω₀ - Fstar) / (η * K)) := by
      have : 1 / lam = 2 * L := by rw [hlamdef]; field_simp
      rw [this]
      have : 2 * L ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
      have hq : 0 ≤ (F ω₀ - Fstar) / K := by positivity
      calc (1 / η + 2 * L) * (F ω₀ - Fstar) / K = (1 / η + 2 * L) * ((F ω₀ - Fstar) / K) := by ring
        _ ≤ (1 / η + 1 / η) * ((F ω₀ - Fstar) / K) := by gcongr
        _ = 2 * ((F ω₀ - Fstar) / (η * K)) := by field_simp; try ring
    have h2 : 2 * G ^ 2 * (1 / (1 - 1 / 2) + 2 * η / lam) * (eh + eb)
        ≤ 2 * (4 * G ^ 2 * (eh + eb)) := by
      have : 2 * η / lam = 4 * (η * L) := by rw [hlamdef]; field_simp; try ring
      rw [this]
      have hG : 0 ≤ G ^ 2 * (eh + eb) := by positivity
      nlinarith
    have h3 : 4 * G ^ 2 * η / (lam * ng) * ((D + B) ^ 2 + 2 * (eh + eb))
        = 2 * (4 * L * G ^ 2 * η / ng * ((D + B) ^ 2 + 2 * (eh + eb))) := by
      rw [hlamdef]; field_simp; try ring
    have : (4 : ℝ) / (3 * (1 - 1 / 2)) = 8 / 3 := by norm_num
    rw [this]
    have hs : 0 ≤ 4 * L * G ^ 2 * η / ng * ((D + B) ^ 2 + 2 * (eh + eb)) := by positivity
    nlinarith
  have hcc : c0 * (16 / 3) = 18 + 12 * Real.sqrt 2 := by simp only [c0]; ring
  calc (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∫ s, ‖gradMap Ω gradF (1 / L) (w k s)‖ ^ 2 ∂μ
      ≤ (1 / (K : ℝ)) * (c0 * ∑ k ∈ Finset.range K, ∫ s, ‖moreauGrad Ω F lam (w k s)‖ ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = c0 * ((1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∫ s, ‖moreauGrad Ω F lam (w k s)‖ ^ 2 ∂μ) := by
        ring
    _ ≤ c0 * (16 / 3 * ((F ω₀ - Fstar) / (η * K) + 4 * G ^ 2 * (eh + eb)
          + 4 * L * G ^ 2 * η / ng * ((D + B) ^ 2 + 2 * (eh + eb)))) :=
        mul_le_mul_of_nonneg_left (hC5.trans hrhs) hc0
    _ = _ := by rw [← mul_assoc, hcc]

end TheoremC5

/-! ## Corollary C.6 (balanced stepsize) -/

/-- The scalar optimization behind **Corollary C.6**: for `c_opt, c_var > 0`, `L > 0` and
`η = min(1/(2L), η⋆)` with `η⋆ = √(c_opt / c_var)`,
`c_opt/η + c_var η ≤ 2L c_opt + 2√(c_opt c_var)`. -/
theorem balanced_stepsize_bound {copt cvar L : ℝ} (hco : 0 < copt) (hcv : 0 < cvar)
    (hL : 0 < L) :
    copt / min (1 / (2 * L)) (Real.sqrt (copt / cvar))
      + cvar * min (1 / (2 * L)) (Real.sqrt (copt / cvar))
      ≤ 2 * L * copt + 2 * Real.sqrt (copt * cvar) := by
  set ηs := Real.sqrt (copt / cvar) with hηs
  have hηspos : 0 < ηs := Real.sqrt_pos.2 (div_pos hco hcv)
  set η := min (1 / (2 * L)) ηs
  have hηpos : 0 < η := lt_min (by positivity) hηspos
  have hinv : 1 / η ≤ 2 * L + 1 / ηs := by
    have : 0 < 1 / ηs := by positivity
    rcases min_choice (1 / (2 * L)) ηs with h | h
    · rw [show η = 1 / (2 * L) from h, one_div_one_div]; linarith
    · rw [show η = ηs from h]; linarith [hL]
  have hle : η ≤ ηs := min_le_right _ _
  have hsq : ηs ^ 2 = copt / cvar := Real.sq_sqrt (div_pos hco hcv).le
  -- `copt / ηs = cvar ηs = √(copt cvar)`
  have key1 : cvar * ηs = Real.sqrt (copt * cvar) := by
    have : cvar * ηs = Real.sqrt (cvar ^ 2 * (copt / cvar)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcv.le]
    rw [this]; congr 1; field_simp; try ring
  have key2 : copt / ηs = Real.sqrt (copt * cvar) := by
    rw [← key1]; field_simp; rw [hsq]; field_simp
  calc copt / η + cvar * η = copt * (1 / η) + cvar * η := by ring
    _ ≤ copt * (2 * L + 1 / ηs) + cvar * ηs := by
        gcongr
    _ = 2 * L * copt + copt / ηs + cvar * ηs := by ring
    _ = 2 * L * copt + 2 * Real.sqrt (copt * cvar) := by rw [key1, key2]; ring

/-- `η⋆` of Corollary C.6 is `√(c_opt / c_var)` with `c_opt = ΔF/K`, `c_var = 4LG²σ²/n_g`:
`√((ΔF/K) / (4LG²σ²/n_g)) = (1/(2Gσ)) √(ΔF n_g / (L K))`. -/
theorem etaStar_eq {ΔF K L G σ ng : ℝ} (_hΔ : 0 ≤ ΔF) (hK : 0 < K) (hL : 0 < L) (hG : 0 < G)
    (hσ : 0 < σ) (hng : 0 < ng) :
    Real.sqrt ((ΔF / K) / (4 * L * G ^ 2 * σ ^ 2 / ng))
      = 1 / (2 * G * σ) * Real.sqrt (ΔF * ng / (L * K)) := by
  have h1 : (ΔF / K) / (4 * L * G ^ 2 * σ ^ 2 / ng) = (1 / (2 * G * σ)) ^ 2 * (ΔF * ng / (L * K)) := by
    field_simp; try ring
  rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- **Corollary C.6** (balanced stepsize). Let `σ² := (D+B)² + 2(e_h+e_b) > 0`, `G > 0`,
`ΔF > 0`, and suppose that the bound of Theorem 2.4 holds for every admissible
`η ∈ (0, 1/(2L)]`. Then, for `η = min(1/(2L), η⋆)` with `η⋆ = (1/(2Gσ)) √(ΔF n_g/(L K))`,

`(1/K) Σ E‖G_{1/L}(ω_k)‖² ≤ 2c [ LΔF/K + 2Gσ √(LΔF/(K n_g)) + 2G²(e_h+e_b) ]`. -/
theorem corollary_C6 {c L G σ ΔF eh eb : ℝ} {K ng : ℕ} (hc : 0 ≤ c) (hL : 0 < L) (hG : 0 < G)
    (hσ : 0 < σ) (hΔ : 0 < ΔF) (hK : 0 < K) (hng : 0 < ng) (_hehb : 0 ≤ eh + eb)
    (avgGradMap : ℝ → ℝ)
    (hThm24 : ∀ η, 0 < η → η ≤ 1 / (2 * L) →
      avgGradMap η ≤ c * (ΔF / (η * K) + 4 * G ^ 2 * (eh + eb) + 4 * L * G ^ 2 * η / ng * σ ^ 2)) :
    avgGradMap (min (1 / (2 * L)) (1 / (2 * G * σ) * Real.sqrt (ΔF * ng / (L * K))))
      ≤ 2 * c * (L * ΔF / K + 2 * G * σ * Real.sqrt (L * ΔF / (K * ng))
          + 2 * G ^ 2 * (eh + eb)) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hngr : (0 : ℝ) < ng := by exact_mod_cast hng
  set copt := ΔF / K
  set cvar := 4 * L * G ^ 2 * σ ^ 2 / ng
  have hco : 0 < copt := by positivity
  have hcv : 0 < cvar := by positivity
  have hηs : 1 / (2 * G * σ) * Real.sqrt (ΔF * ng / (L * K)) = Real.sqrt (copt / cvar) :=
    (etaStar_eq hΔ.le hKr hL hG hσ hngr).symm
  rw [hηs]
  set η := min (1 / (2 * L)) (Real.sqrt (copt / cvar))
  have hηpos : 0 < η := lt_min (by positivity) (Real.sqrt_pos.2 (div_pos hco hcv))
  have h := hThm24 η hηpos (min_le_left _ _)
  have hb := balanced_stepsize_bound hco hcv hL
  have e1 : ΔF / (η * K) + 4 * G ^ 2 * (eh + eb) + 4 * L * G ^ 2 * η / ng * σ ^ 2
      = (copt / η + cvar * η) + 4 * G ^ 2 * (eh + eb) := by
    simp only [copt, cvar]; field_simp; try ring
  have e2 : Real.sqrt (copt * cvar) = 2 * G * σ * Real.sqrt (L * ΔF / (K * ng)) := by
    have : copt * cvar = (2 * G * σ) ^ 2 * (L * ΔF / (K * ng)) := by
      simp only [copt, cvar]; field_simp; try ring
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [e1] at h
  calc avgGradMap η ≤ c * ((copt / η + cvar * η) + 4 * G ^ 2 * (eh + eb)) := h
    _ ≤ c * ((2 * L * copt + 2 * Real.sqrt (copt * cvar)) + 4 * G ^ 2 * (eh + eb)) := by
        gcongr
    _ = 2 * c * (L * ΔF / K + 2 * G * σ * Real.sqrt (L * ΔF / (K * ng))
          + 2 * G ^ 2 * (eh + eb)) := by
        rw [e2]; simp only [copt]; ring

end BilevelNTK
