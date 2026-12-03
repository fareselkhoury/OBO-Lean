/-
# Theorem 2.4 for Algorithm 1

The paper's step "`E_k[ξ_k] = 0` since the mini-batch is fresh" (Lemma C.4, footnote 3) and the
conditional versions of Lemmas C.1–C.3 are made rigorous here.

* `integral_indepFun_comp`, `condExp_indep_comp`: the freezing lemma. If `B` is independent of
  `𝓕` and `H` is `𝓕`-measurable, then `E[Φ(H, B) | 𝓕] = ψ(H)` with `ψ(h) = E[Φ(h, B)]`.
* `Algorithm1`: a probabilistic model of Algorithm 1 (data and initialization, fresh i.i.d.
  mini-batches independent of the past, plug-in estimator (4)).
* `Algorithm1.sgdRun`: the iterates form an `SGDRun` with bias `G² e_a` and variance
  `(2G²/n_g)(e_a + (D + B)²)`, where `e_a = E sup_ω ‖â_ω - a⋆_ω‖²`.

Main results
* `theorem_2_4_algorithm`: Theorem 2.4 for Algorithm 1, end to end.
-/
import BilevelNTK.SGD
import BilevelNTK.Estimator
import BilevelNTK.Rates

open scoped RealInnerProductSpace
open Set MeasureTheory Filter ProbabilityTheory

noncomputable section

namespace BilevelNTK

/-! ## The freezing lemma -/

section Freezing

variable {Ωp : Type*} {m m0 : MeasurableSpace Ωp} {μ : Measure Ωp} [IsProbabilityMeasure μ]
variable {𝓗 𝓑 F : Type*} [MeasurableSpace 𝓗] [MeasurableSpace 𝓑]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- **Freezing lemma** (integral form): for independent `H` and `B`,
`E[Φ(H, B)] = E[ψ(H)]` with `ψ(h) = ∫ Φ(h, b) d(law B)(b)`. -/
theorem integral_indepFun_comp {H : Ωp → 𝓗} {B : Ωp → 𝓑} (hH : Measurable H)
    (hB : Measurable B) (hind : IndepFun H B μ) {Φ : 𝓗 × 𝓑 → F} (hΦ : StronglyMeasurable Φ)
    (hint : Integrable (fun ω => Φ (H ω, B ω)) μ) :
    ∫ ω, Φ (H ω, B ω) ∂μ = ∫ ω, (∫ b, Φ (H ω, b) ∂(μ.map B)) ∂μ := by
  have hmap : μ.map (fun ω => (H ω, B ω)) = (μ.map H).prod (μ.map B) :=
    (indepFun_iff_map_prod_eq_prod_map_map hH.aemeasurable hB.aemeasurable).1 hind
  have hHB : Measurable fun ω => (H ω, B ω) := hH.prodMk hB
  haveI : IsProbabilityMeasure (μ.map B) := Measure.isProbabilityMeasure_map hB.aemeasurable
  haveI : IsProbabilityMeasure (μ.map H) := Measure.isProbabilityMeasure_map hH.aemeasurable
  have hint' : Integrable Φ ((μ.map H).prod (μ.map B)) := by
    rw [← hmap]
    exact (integrable_map_measure hΦ.aestronglyMeasurable hHB.aemeasurable).2 hint
  calc ∫ ω, Φ (H ω, B ω) ∂μ = ∫ p, Φ p ∂(μ.map fun ω => (H ω, B ω)) :=
        (integral_map hHB.aemeasurable hΦ.aestronglyMeasurable).symm
    _ = ∫ p, Φ p ∂((μ.map H).prod (μ.map B)) := by rw [hmap]
    _ = ∫ h, ∫ b, Φ (h, b) ∂(μ.map B) ∂(μ.map H) := integral_prod _ hint'
    _ = ∫ ω, ∫ b, Φ (H ω, b) ∂(μ.map B) ∂μ :=
        integral_map hH.aemeasurable hΦ.integral_prod_right'.aestronglyMeasurable

/-- **Freezing lemma** (conditional form): if `H` is `m`-measurable and `B` is independent of
`m`, then `E[Φ(H, B) | m] = ψ(H)` a.e., `ψ(h) = ∫ Φ(h, b) d(law B)(b)`, for bounded `Φ`. -/
theorem condExp_indep_comp (hm : m ≤ m0) {H : Ωp → 𝓗} {B : Ωp → 𝓑}
    (hH : Measurable[m] H) (hB : Measurable B)
    (hind : Indep m (MeasurableSpace.comap B inferInstance) μ) {Φ : 𝓗 × 𝓑 → F}
    (hΦ : StronglyMeasurable Φ) {C : ℝ} (hC : ∀ p, ‖Φ p‖ ≤ C) :
    μ[fun ω => Φ (H ω, B ω)|m] =ᵐ[μ] fun ω => ∫ b, Φ (H ω, b) ∂(μ.map B) := by
  haveI : IsProbabilityMeasure (μ.map B) := Measure.isProbabilityMeasure_map hB.aemeasurable
  have hHm : Measurable H := hH.mono hm le_rfl
  have hint : Integrable (fun ω => Φ (H ω, B ω)) μ :=
    Integrable.of_bound (C := C) (hΦ.comp_measurable (hHm.prodMk hB)).aestronglyMeasurable
      (Eventually.of_forall fun ω => hC _)
  have hψ : StronglyMeasurable fun h => ∫ b, Φ (h, b) ∂(μ.map B) := hΦ.integral_prod_right'
  have hψb : ∀ h, ‖∫ b, Φ (h, b) ∂(μ.map B)‖ ≤ C := fun h => by
    calc ‖∫ b, Φ (h, b) ∂(μ.map B)‖ ≤ ∫ _b, C ∂(μ.map B) :=
          norm_integral_le_of_norm_le (integrable_const _) (Eventually.of_forall fun b => hC _)
      _ = C := by simp
  have hψint : Integrable (fun ω => ∫ b, Φ (H ω, b) ∂(μ.map B)) μ :=
    Integrable.of_bound (C := C) (hψ.comp_measurable hHm).aestronglyMeasurable
      (Eventually.of_forall fun ω => hψb _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hint (fun A _ _ => hψint.integrableOn)
    ?_ (hψ.comp_measurable hH).aestronglyMeasurable).symm
  intro A hA _
  -- couple the indicator of `A` with `H`
  set H' : Ωp → ℝ × 𝓗 := fun ω => (A.indicator (fun _ => (1 : ℝ)) ω, H ω)
  have hH' : Measurable[m] H' := (measurable_const.indicator hA).prodMk hH
  have hind' : IndepFun H' B μ := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hind hH'.comap_le
  set Φ' : (ℝ × 𝓗) × 𝓑 → F := fun p => p.1.1 • Φ (p.1.2, p.2)
  have hΦ' : StronglyMeasurable Φ' :=
    (measurable_fst.fst.stronglyMeasurable).smul
      (hΦ.comp_measurable (measurable_fst.snd.prodMk measurable_snd))
  have hind_eq : ∀ ω, A.indicator (fun _ => (1 : ℝ)) ω • Φ (H ω, B ω)
      = A.indicator (fun ω => Φ (H ω, B ω)) ω := fun ω => by
    by_cases h : ω ∈ A <;> simp [h]
  have hind_eq' : ∀ ω, A.indicator (fun _ => (1 : ℝ)) ω • ∫ b, Φ (H ω, b) ∂(μ.map B)
      = A.indicator (fun ω => ∫ b, Φ (H ω, b) ∂(μ.map B)) ω := fun ω => by
    by_cases h : ω ∈ A <;> simp [h]
  have hint' : Integrable (fun ω => Φ' (H' ω, B ω)) μ := by
    simp only [Φ', H', hind_eq]
    exact hint.indicator (hm _ hA)
  have key := integral_indepFun_comp (hH'.mono hm le_rfl) hB hind' hΦ' hint'
  simp only [Φ', H', integral_smul] at key
  simp_rw [hind_eq, hind_eq'] at key
  rw [integral_indicator (hm _ hA), integral_indicator (hm _ hA)] at key
  exact key.symm

end Freezing

/-! ## A probabilistic model of Algorithm 1 -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {T 𝒳 𝒵 𝒮 : Type*} [MeasurableSpace T] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
  [MeasurableSpace 𝒮]
variable {Ωp : Type*} {m0 : MeasurableSpace Ωp} {μ : Measure Ωp} [IsProbabilityMeasure μ]

/-- **Algorithm 1** (probabilistic model). `S` collects all the randomness used to build the
estimators (`D_in`, `D_out`, initializations); `batch k = B_g^k ∼ P^{⊗ n_g}` is the fresh
mini-batch of iteration `k`, independent of the history `𝓕_k ⊇ σ(S, B_g^0, …, B_g^{k-1})`;
`ahat ω s` is the adjoint estimate `â_ω = -ĥ_ω + b̂` built from `s`, and `Ξ(s)` dominates
`sup_{ω ∈ Ω} ‖â_ω - a⋆_ω‖²_{L²}` (equal to it when the supremum is measurable). -/
structure Algorithm1 (pb : BilevelLS E T 𝒳 𝒵) (Ω : Set E) (μ : Measure Ωp)
    (ℱ : MeasureTheory.Filtration ℕ m0) (ng : ℕ) where
  S : Ωp → 𝒮
  batch : ℕ → Ωp → (Fin ng → T)
  ahat : E → 𝒮 → T → ℝ
  M : ℝ
  Ξ : 𝒮 → ℝ
  S_meas : Measurable[ℱ 0] S
  batch_meas : ∀ k, Measurable[ℱ (k + 1)] (batch k)
  batch_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (batch k) inferInstance) μ
  batch_law : ∀ k, μ.map (batch k) = Measure.pi fun _ => pb.P
  ahat_meas : Measurable fun p : (𝒮 × E) × T => ahat p.1.2 p.1.1 p.2
  ahat_bound : ∀ ω s t, |ahat ω s t| ≤ M
  dg_meas : Measurable fun p : E × 𝒵 => pb.dg p.1 p.2
  Ξ_meas : Measurable Ξ
  Ξ_ge : ∀ ω ∈ Ω, ∀ s, ∫ t, (ahat ω s t - pb.astar ω t) ^ 2 ∂pb.P ≤ Ξ s
  Ξ_int : Integrable (fun ω => Ξ (S ω)) μ

namespace Algorithm1

variable {pb : BilevelLS E T 𝒳 𝒵} {Ω : Set E} {ℱ : MeasureTheory.Filtration ℕ m0} {ng : ℕ}
variable (alg : Algorithm1 (𝒮 := 𝒮) pb Ω μ ℱ ng)

/-- The iterates `ω_{k+1} = Π_Ω(ω_k - η ∇̂F(ω_k))` of Algorithm 1. -/
def iter (η : ℝ) (ω₀ : E) : ℕ → Ωp → E
  | 0 => fun _ => ω₀
  | k + 1 => fun ω => proj Ω (iter η ω₀ k ω -
      η • pb.gradEst (alg.ahat (iter η ω₀ k ω) (alg.S ω)) (iter η ω₀ k ω) (alg.batch k ω))

/-- The plug-in estimator `∇̂F(ω_k)` (Equation (4)). -/
def gk (η : ℝ) (ω₀ : E) (k : ℕ) (ω : Ωp) : E :=
  pb.gradEst (alg.ahat (alg.iter η ω₀ k ω) (alg.S ω)) (alg.iter η ω₀ k ω) (alg.batch k ω)

/-- Its conditional mean `∇̃F(ω_k) = -E_P[∂_ω g_{ω_k}(z) â_{ω_k}(x)]` (Lemma C.1). -/
def vk (η : ℝ) (ω₀ : E) (k : ℕ) (ω : Ωp) : E :=
  pb.gradTilde (alg.ahat (alg.iter η ω₀ k ω) (alg.S ω)) (alg.iter η ω₀ k ω)

/-- The estimator as a jointly measurable function of `((s, ω), β)`. -/
def Φ0 (p : (𝒮 × E) × (Fin ng → T)) : E := pb.gradEst (alg.ahat p.1.2 p.1.1) p.1.2 p.2

/-- Same, with the outer variable projected onto `Ω` (agrees with `Φ0` on `Ω`; bounded). -/
def Φ (p : (𝒮 × E) × (Fin ng → T)) : E :=
  pb.gradEst (alg.ahat (proj Ω p.1.2) p.1.1) (proj Ω p.1.2) p.2

omit [IsProbabilityMeasure μ] in
theorem measurable_Φ0 : Measurable alg.Φ0 := by
  unfold Φ0 BilevelLS.gradEst BilevelLS.Usum
  refine Measurable.const_smul (Finset.measurable_sum _ fun l _ => ?_) _
  refine Measurable.neg (Measurable.smul ?_ ?_)
  · exact alg.ahat_meas.comp ((measurable_fst.fst.prodMk measurable_fst.snd).prodMk
      ((measurable_pi_apply l).comp measurable_snd))
  · exact alg.dg_meas.comp (measurable_fst.snd.prodMk
      (pb.measZ.comp ((measurable_pi_apply l).comp measurable_snd)))

omit [IsProbabilityMeasure μ] in
theorem measurable_Φ (hΩ : FeasibleSet Ω) : Measurable alg.Φ := by
  have : alg.Φ = alg.Φ0 ∘ fun p => ((p.1.1, proj Ω p.1.2), p.2) := rfl
  rw [this]
  exact alg.measurable_Φ0.comp ((measurable_fst.fst.prodMk
    (hΩ.continuous_proj.measurable.comp measurable_fst.snd)).prodMk measurable_snd)

omit [BorelSpace E] [IsProbabilityMeasure μ] in
omit [FiniteDimensional ℝ E] in
theorem norm_Φ_le (hΩ : FeasibleSet Ω) (hΩU : Ω ⊆ pb.U) (hng : 0 < ng) (p) :
    ‖alg.Φ p‖ ≤ pb.G * alg.M := by
  unfold Φ BilevelLS.gradEst
  have hngr : (0 : ℝ) < ng := by exact_mod_cast hng
  have hU : proj Ω p.1.2 ∈ pb.U := hΩU (hΩ.proj_mem _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / ng)]
  calc 1 / (ng : ℝ) * ‖∑ l, pb.Usum (alg.ahat (proj Ω p.1.2) p.1.1) (proj Ω p.1.2) (p.2 l)‖
      ≤ 1 / ng * ∑ _l : Fin ng, pb.G * alg.M := by
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        exact (BilevelLS.norm_Usum_le hU _ _).trans
          (mul_le_mul_of_nonneg_left (alg.ahat_bound _ _ _) pb.G_nonneg)
    _ = pb.G * alg.M := by simp; field_simp

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem iter_mem (hΩ : FeasibleSet Ω) {η : ℝ} {ω₀ : E} (hω₀ : ω₀ ∈ Ω) (k : ℕ) (ω : Ωp) :
    alg.iter η ω₀ k ω ∈ Ω := by
  cases k with
  | zero => exact hω₀
  | succ k => exact hΩ.proj_mem _

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem gk_eq (hΩ : FeasibleSet Ω) {η : ℝ} {ω₀ : E} (hω₀ : ω₀ ∈ Ω) (k : ℕ) (ω : Ωp) :
    alg.gk η ω₀ k ω = alg.Φ ((alg.S ω, alg.iter η ω₀ k ω), alg.batch k ω) := by
  simp [gk, Φ, hΩ.proj_of_mem (alg.iter_mem hΩ hω₀ k ω)]

omit [IsProbabilityMeasure μ] in
theorem measurable_iter (hΩ : FeasibleSet Ω) (η : ℝ) (ω₀ : E) :
    ∀ k, Measurable[ℱ k] (alg.iter η ω₀ k)
  | 0 => measurable_const
  | k + 1 => by
      have hS : Measurable[ℱ (k + 1)] alg.S := alg.S_meas.mono (ℱ.mono (Nat.zero_le _)) le_rfl
      have hw : Measurable[ℱ (k + 1)] (alg.iter η ω₀ k) :=
        (measurable_iter hΩ η ω₀ k).mono (ℱ.mono (Nat.le_succ k)) le_rfl
      have hΦ0 : Measurable[ℱ (k + 1)]
          (fun ω => alg.Φ0 ((alg.S ω, alg.iter η ω₀ k ω), alg.batch k ω)) :=
        alg.measurable_Φ0.comp ((hS.prodMk hw).prodMk (alg.batch_meas k))
      exact hΩ.continuous_proj.measurable.comp (hw.sub (hΦ0.const_smul η))

/-- The iterates of Algorithm 1 satisfy all hypotheses of Theorem C.5, with
`bias = G² E[Ξ]` (Lemma C.2) and `var = (2G²/n_g)(E[Ξ] + (D+B)²)` (Lemma C.3). -/
theorem sgdRun (hΩ : FeasibleSet Ω) (hΩU : Ω ⊆ pb.U) (hng : 0 < ng) {η : ℝ} {ω₀ : E}
    (hω₀ : ω₀ ∈ Ω) :
    SGDRun Ω pb.hyperGrad η ω₀ μ ℱ (alg.iter η ω₀) (alg.gk η ω₀) (alg.vk η ω₀)
      (pb.G ^ 2 * ∫ ω, alg.Ξ (alg.S ω) ∂μ)
      (2 * pb.G ^ 2 / ng * (∫ ω, alg.Ξ (alg.S ω) ∂μ + (pb.D + pb.B) ^ 2)) := by
  have hmem := alg.iter_mem hΩ (η := η) hω₀
  have hwm : ∀ k, Measurable (alg.iter η ω₀ k) := fun k =>
    (alg.measurable_iter hΩ η ω₀ k).mono (ℱ.le k) le_rfl
  have hSm : Measurable alg.S := alg.S_meas.mono (ℱ.le 0) le_rfl
  have hBm : ∀ k, Measurable (alg.batch k) := fun k => (alg.batch_meas k).mono (ℱ.le _) le_rfl
  have hΦm := alg.measurable_Φ hΩ
  have hΦb := alg.norm_Φ_le hΩ hΩU hng
  set Pn : Measure (Fin ng → T) := Measure.pi fun _ => pb.P
  -- `ψ(s, ω) = ∫ Φ((s, ω), β) dP^n = ∇̃F(Π ω)` by Lemma C.1
  have hadm : ∀ ω s, BilevelLS.AdmissibleAdjoint pb.P (alg.ahat ω s) := fun ω s =>
    { meas := (alg.ahat_meas.comp ((measurable_const.prodMk measurable_const).prodMk
        measurable_id)).aestronglyMeasurable
      sq_int := Integrable.of_bound (C := alg.M ^ 2)
        ((alg.ahat_meas.comp ((measurable_const.prodMk measurable_const).prodMk
          measurable_id)).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (alg.ahat_bound _ _ _) 2) }
  have hψ : ∀ h : 𝒮 × E, ∫ β, alg.Φ (h, β) ∂Pn
      = pb.gradTilde (alg.ahat (proj Ω h.2) h.1) (proj Ω h.2) := fun h =>
    BilevelLS.lemma_C1 (hadm (proj Ω h.2) h.1) (hΩU (hΩ.proj_mem h.2)) hng
  have hvk : ∀ k ω, alg.vk η ω₀ k ω = ∫ β, alg.Φ ((alg.S ω, alg.iter η ω₀ k ω), β) ∂Pn := by
    intro k ω
    rw [hψ]; simp [vk, hΩ.proj_of_mem (hmem k ω)]
  have hH : ∀ k, Measurable[ℱ k] fun ω => (alg.S ω, alg.iter η ω₀ k ω) := fun k =>
    (alg.S_meas.mono (ℱ.mono (Nat.zero_le _)) le_rfl).prodMk (alg.measurable_iter hΩ η ω₀ k)
  have hgk : ∀ k, alg.gk η ω₀ k = fun ω => alg.Φ ((alg.S ω, alg.iter η ω₀ k ω), alg.batch k ω) :=
    fun k => funext (alg.gk_eq hΩ hω₀ k)
  have hgint : ∀ k, Integrable (alg.gk η ω₀ k) μ := fun k => by
    rw [hgk]
    exact Integrable.of_bound (C := pb.G * alg.M)
      (hΦm.comp (((hSm.prodMk (hwm k))).prodMk (hBm k))).aestronglyMeasurable
      (Eventually.of_forall fun ω => hΦb _)
  -- conditional mean (Lemma C.1 + freezing)
  have hcond : ∀ k, alg.vk η ω₀ k =ᵐ[μ] μ[alg.gk η ω₀ k|ℱ k] := by
    intro k
    rw [hgk]
    have := condExp_indep_comp (ℱ.le k) (hH k) (hBm k) (alg.batch_indep k)
      hΦm.stronglyMeasurable hΦb
    rw [alg.batch_law k] at this
    have h1 : alg.vk η ω₀ k = fun ω => ∫ β, alg.Φ ((alg.S ω, alg.iter η ω₀ k ω), β) ∂Pn :=
      funext (hvk k)
    rw [h1]
    exact this.symm
  -- measurability of `ψ` and boundedness
  have hψm : StronglyMeasurable fun h : 𝒮 × E => ∫ β, alg.Φ (h, β) ∂Pn :=
    hΦm.stronglyMeasurable.integral_prod_right'
  have hψb : ∀ h : 𝒮 × E, ‖∫ β, alg.Φ (h, β) ∂Pn‖ ≤ pb.G * alg.M := fun h => by
    calc ‖∫ β, alg.Φ (h, β) ∂Pn‖ ≤ ∫ _β, pb.G * alg.M ∂Pn :=
          norm_integral_le_of_norm_le (integrable_const _) (Eventually.of_forall fun β => hΦb _)
      _ = pb.G * alg.M := by simp [Pn]
  have hvk' : ∀ k, alg.vk η ω₀ k = fun ω => ∫ β, alg.Φ ((alg.S ω, alg.iter η ω₀ k ω), β) ∂Pn :=
    fun k => funext (hvk k)
  -- the hypergradient along the iterates
  have hgradc : ContinuousOn pb.hyperGrad Ω := fun x hx =>
    (LipschitzOnWith.continuousOn (K := ⟨_, pb.prop_2_1.nonneg⟩)
      (LipschitzOnWith.of_dist_le_mul fun a ha b hb => by
        simpa [dist_eq_norm] using pb.hyperGrad_lipschitz (hΩU ha) (hΩU hb))) x hx
  have hgradp : Continuous fun x => pb.hyperGrad (proj Ω x) :=
    hgradc.comp_continuous hΩ.continuous_proj (fun x => hΩ.proj_mem x)
  have hgradm : ∀ k, Measurable fun ω => pb.hyperGrad (alg.iter η ω₀ k ω) := fun k => by
    have : (fun ω => pb.hyperGrad (alg.iter η ω₀ k ω))
        = fun ω => pb.hyperGrad (proj Ω (alg.iter η ω₀ k ω)) := by
      funext ω; rw [hΩ.proj_of_mem (hmem k ω)]
    rw [this]; exact hgradp.measurable.comp (hwm k)
  have hgradb : ∀ x ∈ pb.U, ‖pb.hyperGrad x‖ ≤ pb.G * (pb.D + pb.B) := fun x hx => by
    unfold BilevelLS.hyperGrad
    rw [norm_neg]
    calc _ ≤ ∫ _t, (pb.D + pb.B) * pb.G ∂pb.P := by
          refine norm_integral_le_of_norm_le (integrable_const _) ?_
          filter_upwards [pb.lemma_F3_a hx] with t ht
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul ht (pb.dg_bound x hx _) (norm_nonneg _)
            (add_nonneg pb.D_nonneg pb.B_nonneg)
      _ = _ := by simp; ring
  have hvm : ∀ k, Measurable (alg.vk η ω₀ k) := fun k => by
    rw [hvk']; exact hψm.measurable.comp (hSm.prodMk (hwm k))
  have hgm : ∀ k, Measurable (alg.gk η ω₀ k) := fun k => by
    rw [hgk]; exact hΦm.comp ((hSm.prodMk (hwm k)).prodMk (hBm k))
  -- pointwise bias bound (Lemma C.2)
  have hbias_pt : ∀ k ω, ‖alg.vk η ω₀ k ω - pb.hyperGrad (alg.iter η ω₀ k ω)‖ ^ 2
      ≤ pb.G ^ 2 * alg.Ξ (alg.S ω) := by
    intro k ω
    have h1 := BilevelLS.lemma_C2 (hadm (alg.iter η ω₀ k ω) (alg.S ω)) (hΩU (hmem k ω))
    exact h1.trans (mul_le_mul_of_nonneg_left (alg.Ξ_ge _ (hmem k ω) _) (sq_nonneg _))
  have hbias_int : ∀ k, Integrable (fun ω => ‖alg.vk η ω₀ k ω -
      pb.hyperGrad (alg.iter η ω₀ k ω)‖ ^ 2) μ := fun k =>
    Integrable.of_bound (C := (pb.G * alg.M + pb.G * (pb.D + pb.B)) ^ 2)
      (((hvm k).sub (hgradm k)).norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : ‖alg.vk η ω₀ k ω‖ ≤ pb.G * alg.M := by rw [hvk]; exact hψb _
        have h2 := hgradb _ (hΩU (hmem k ω))
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add h1 h2)) 2)
  -- variance: freezing (integral form) + Lemma C.3
  have hvar_int : ∀ k, Integrable (fun ω => ‖alg.gk η ω₀ k ω - alg.vk η ω₀ k ω‖ ^ 2) μ :=
    fun k => Integrable.of_bound (C := (2 * (pb.G * alg.M)) ^ 2)
      (((hgm k).sub (hvm k)).norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : ‖alg.gk η ω₀ k ω‖ ≤ pb.G * alg.M := by rw [alg.gk_eq hΩ hω₀]; exact hΦb _
        have h2 : ‖alg.vk η ω₀ k ω‖ ≤ pb.G * alg.M := by rw [hvk]; exact hψb _
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
        linarith)
  have hvar_le : ∀ k, ∫ ω, ‖alg.gk η ω₀ k ω - alg.vk η ω₀ k ω‖ ^ 2 ∂μ
      ≤ 2 * pb.G ^ 2 / ng * (∫ ω, alg.Ξ (alg.S ω) ∂μ + (pb.D + pb.B) ^ 2) := by
    intro k
    set Φ2 : (𝒮 × E) × (Fin ng → T) → ℝ :=
      fun p => ‖alg.Φ p - ∫ β, alg.Φ (p.1, β) ∂Pn‖ ^ 2
    have hΦ2 : StronglyMeasurable Φ2 :=
      ((hΦm.sub (hψm.measurable.comp measurable_fst)).norm.pow_const 2).stronglyMeasurable
    have hind : IndepFun (fun ω => (alg.S ω, alg.iter η ω₀ k ω)) (alg.batch k) μ := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_left (alg.batch_indep k) (hH k).comap_le
    have heq : (fun ω => ‖alg.gk η ω₀ k ω - alg.vk η ω₀ k ω‖ ^ 2)
        = fun ω => Φ2 ((alg.S ω, alg.iter η ω₀ k ω), alg.batch k ω) := by
      funext ω; simp only [Φ2, alg.gk_eq hΩ hω₀, hvk]
    have hfr := integral_indepFun_comp ((hSm.prodMk (hwm k))) (hBm k) hind hΦ2
      (by rw [← heq]; exact hvar_int k)
    rw [heq, hfr, alg.batch_law k]
    -- inner integral: Lemma C.3
    have hinner : ∀ ω, ∫ β, Φ2 ((alg.S ω, alg.iter η ω₀ k ω), β) ∂Pn
        ≤ 2 * pb.G ^ 2 / ng * (alg.Ξ (alg.S ω) + (pb.D + pb.B) ^ 2) := by
      intro ω
      have hw := hmem k ω
      have hC3 := BilevelLS.lemma_C3 (hadm (alg.iter η ω₀ k ω) (alg.S ω)) (hΩU hw) hng
      have e : ∀ β, Φ2 ((alg.S ω, alg.iter η ω₀ k ω), β)
          = ‖pb.gradEst (alg.ahat (alg.iter η ω₀ k ω) (alg.S ω)) (alg.iter η ω₀ k ω) β -
            pb.gradTilde (alg.ahat (alg.iter η ω₀ k ω) (alg.S ω)) (alg.iter η ω₀ k ω)‖ ^ 2 := by
        intro β
        show ‖alg.Φ ((alg.S ω, alg.iter η ω₀ k ω), β) -
          ∫ β', alg.Φ ((alg.S ω, alg.iter η ω₀ k ω), β') ∂Pn‖ ^ 2 = _
        rw [hψ]
        simp only [Φ, hΩ.proj_of_mem hw]
      simp_rw [e]
      refine hC3.trans ?_
      gcongr
      exact alg.Ξ_ge _ hw _
    calc ∫ ω, ∫ β, Φ2 ((alg.S ω, alg.iter η ω₀ k ω), β) ∂Pn ∂μ
        ≤ ∫ ω, 2 * pb.G ^ 2 / ng * (alg.Ξ (alg.S ω) + (pb.D + pb.B) ^ 2) ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun ω =>
            integral_nonneg fun β => sq_nonneg _) ?_ (Eventually.of_forall hinner)
          exact (alg.Ξ_int.add (integrable_const _)).const_mul _
      _ = 2 * pb.G ^ 2 / ng * (∫ ω, alg.Ξ (alg.S ω) ∂μ + (pb.D + pb.B) ^ 2) := by
          rw [integral_const_mul, integral_add alg.Ξ_int (integrable_const _), integral_const]
          simp
  exact
    { init := fun _ => rfl
      step := fun k ω => rfl
      adapted := fun k => (alg.measurable_iter hΩ η ω₀ k).stronglyMeasurable
      g_int := hgint
      cond_mean := hcond
      bias_int := hbias_int
      var_int := hvar_int
      bias_le := fun k => by
        calc ∫ ω, ‖alg.vk η ω₀ k ω - pb.hyperGrad (alg.iter η ω₀ k ω)‖ ^ 2 ∂μ
            ≤ ∫ ω, pb.G ^ 2 * alg.Ξ (alg.S ω) ∂μ :=
              integral_mono (hbias_int k) (alg.Ξ_int.const_mul _) (hbias_pt k)
          _ = pb.G ^ 2 * ∫ ω, alg.Ξ (alg.S ω) ∂μ := integral_const_mul _ _
      var_le := hvar_le }

end Algorithm1

/-- **Theorem 2.4 for Algorithm 1 (end to end).** Under Assumptions A and B (bundled in `pb`),
for the iterates of Algorithm 1 with fresh mini-batches of size `n_g`, stepsize
`0 < η ≤ 1/(2𝓛)` (`𝓛 = G² + L(D+B)`, Proposition 2.1), any `K ≥ 1`, and
`e_a = E sup_ω ‖â_ω - a⋆_ω‖² ≤ 2(e_h + e_b)` (Proposition D.6):

`(1/K) Σ_{k<K} E‖G_{1/𝓛}(ω_k)‖² ≤ (18 + 12√2) [ ΔF/(ηK) + 4G²(e_h + e_b)
                                         + (4𝓛G²η/n_g)((D+B)² + 2(e_h + e_b)) ]`. -/
theorem theorem_2_4_algorithm {pb : BilevelLS E T 𝒳 𝒵} {Ω : Set E}
    {ℱ : MeasureTheory.Filtration ℕ m0} {ng : ℕ} (alg : Algorithm1 (𝒮 := 𝒮) pb Ω μ ℱ ng)
    (hΩ : FeasibleSet Ω) (hΩU : Ω ⊆ pb.U) (hng : 0 < ng)
    (hL : 0 < pb.G ^ 2 + pb.Lg * (pb.D + pb.B)) {η : ℝ} (hη : 0 < η)
    (hηL : η ≤ 1 / (2 * (pb.G ^ 2 + pb.Lg * (pb.D + pb.B)))) {ω₀ : E} (hω₀ : ω₀ ∈ Ω)
    {Fstar : ℝ} (hFstar : ∀ y ∈ Ω, Fstar ≤ pb.Fval y) {eh eb : ℝ} (heh : 0 ≤ eh) (heb : 0 ≤ eb)
    (hea : ∫ ω, alg.Ξ (alg.S ω) ∂μ ≤ 2 * (eh + eb)) {K : ℕ} (hK : 0 < K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
        ∫ ω, ‖gradMap Ω pb.hyperGrad (1 / (pb.G ^ 2 + pb.Lg * (pb.D + pb.B)))
          (alg.iter η ω₀ k ω)‖ ^ 2 ∂μ
      ≤ (18 + 12 * Real.sqrt 2) * ((pb.Fval ω₀ - Fstar) / (η * K) + 4 * pb.G ^ 2 * (eh + eb)
          + 4 * (pb.G ^ 2 + pb.Lg * (pb.D + pb.B)) * pb.G ^ 2 * η / ng
            * ((pb.D + pb.B) ^ 2 + 2 * (eh + eb))) := by
  have hrun := alg.sgdRun hΩ hΩU hng hω₀ (η := η)
  have hngr : (0 : ℝ) < ng := by exact_mod_cast hng
  have hrun' : SGDRun Ω pb.hyperGrad η ω₀ μ ℱ (alg.iter η ω₀) (alg.gk η ω₀) (alg.vk η ω₀)
      (2 * pb.G ^ 2 * (eh + eb)) (2 * pb.G ^ 2 / ng * ((pb.D + pb.B) ^ 2 + 2 * (eh + eb))) :=
    { hrun with
      bias_le := fun k => (hrun.bias_le k).trans (by
        have := mul_le_mul_of_nonneg_left hea (sq_nonneg pb.G); linarith)
      var_le := fun k => (hrun.var_le k).trans (by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith) }
  exact theorem_2_4 hΩ hΩU pb.prop_2_1 hL hη hηL hω₀ hFstar heh heb hng hrun' hK

end BilevelNTK
