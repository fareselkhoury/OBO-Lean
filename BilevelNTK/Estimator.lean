/-
# Lemmas C.1–C.3: the plug-in hypergradient estimator

For a fixed outer variable `ω` and a fixed adjoint estimate `â` (the paper's statements
"conditionally on `â_ω`"), the plug-in estimator (4) on a fresh i.i.d. mini-batch of size `n_g`
is `gradEst`, and its conditional mean is `gradTilde`. The conditional statements of the paper
are lifted to the iterations of the algorithm in `Algorithm.lean`.

Main results
* `BilevelLS.lemma_C1`: Lemma C.1 (the estimator is unbiased for `gradTilde`).
* `BilevelLS.lemma_C2`: Lemma C.2 (bias `‖∇̃F(ω) - ∇F(ω)‖² ≤ G² ‖â - a⋆_ω‖²`).
* `BilevelLS.lemma_C3`: Lemma C.3 (variance `≤ (2G²/n_g)(‖â - a⋆_ω‖² + (D + B)²)`).
-/
import BilevelNTK.Hypergradient
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped RealInnerProductSpace
open Set MeasureTheory Filter ProbabilityTheory

noncomputable section

namespace BilevelNTK

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {T 𝒳 𝒵 : Type*} [mT : MeasurableSpace T] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

/-- `(∫ |f|)² ≤ ∫ f²` on a probability space (Jensen / Cauchy–Schwarz). -/
theorem sq_integral_abs_le {μ : Measure T} [IsProbabilityMeasure μ] {f : T → ℝ}
    (hf : AEStronglyMeasurable f μ) (hf2 : Integrable (fun t => f t ^ 2) μ) :
    (∫ t, |f t| ∂μ) ^ 2 ≤ ∫ t, f t ^ 2 ∂μ := by
  have hfa' : AEStronglyMeasurable (fun t => |f t|) μ :=
    continuous_abs.comp_aestronglyMeasurable hf
  have hfa : Integrable (fun t => |f t|) μ := by
    refine Integrable.mono' (hf2.add (integrable_const 1)) hfa' (Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_abs]
    nlinarith [sq_nonneg (|f t| - 1), sq_abs (f t)]
  set c := ∫ t, |f t| ∂μ
  have h0 : 0 ≤ ∫ t, (|f t| - c) ^ 2 ∂μ := integral_nonneg fun t => sq_nonneg _
  have e : ∀ t, (|f t| - c) ^ 2 = f t ^ 2 - 2 * c * |f t| + c ^ 2 := by
    intro t; rw [sub_sq, sq_abs]; ring
  simp_rw [e] at h0
  have i1 : Integrable (fun t => f t ^ 2 - 2 * c * |f t|) μ := hf2.sub (hfa.const_mul _)
  rw [integral_add i1 (integrable_const _), integral_sub hf2 (hfa.const_mul _),
    integral_const_mul, integral_const] at h0
  simp only [measureReal_univ_eq_one, smul_eq_mul, one_mul] at h0
  nlinarith

namespace BilevelLS

variable (pb : BilevelLS E T 𝒳 𝒵)

/-- Summand of the plug-in estimator, `U(t) = -∂_ω g_ω(z) â(x)`. -/
def Usum (ahat : T → ℝ) (ω : E) (t : T) : E := -(ahat t • pb.dg ω (pb.Z t))

/-- The plug-in hypergradient estimator (4) on a mini-batch `β = (t_1, …, t_n)`. -/
def gradEst (ahat : T → ℝ) (ω : E) {n : ℕ} (β : Fin n → T) : E :=
  (1 / (n : ℝ)) • ∑ l, pb.Usum ahat ω (β l)

/-- Its conditional mean `∇̃F(ω) = -E_P[∂_ω g_ω(z) â(x)]`. -/
def gradTilde (ahat : T → ℝ) (ω : E) : E := ∫ t, pb.Usum ahat ω t ∂pb.P

variable {pb}

/-- Standing hypotheses on the frozen adjoint estimate: measurable and square integrable. -/
structure AdmissibleAdjoint (P : Measure T) (ahat : T → ℝ) : Prop where
  meas : AEStronglyMeasurable ahat P
  sq_int : Integrable (fun t => ahat t ^ 2) P

omit [FiniteDimensional ℝ E] in
theorem AdmissibleAdjoint.integrable {ahat : T → ℝ} (ha : AdmissibleAdjoint pb.P ahat) :
    Integrable ahat pb.P := by
  refine Integrable.mono' (ha.sq_int.add (integrable_const 1)) ha.meas
    (Eventually.of_forall fun t => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|ahat t| - 1), sq_abs (ahat t)]

omit [FiniteDimensional ℝ E] in
theorem aestronglyMeasurable_Usum {ahat : T → ℝ} (ha : AdmissibleAdjoint pb.P ahat) (ω : E) :
    AEStronglyMeasurable (pb.Usum ahat ω) pb.P :=
  (ha.meas.smul ((pb.meas_dg ω).comp_measurable pb.measZ).aestronglyMeasurable).neg

omit [FiniteDimensional ℝ E] in
theorem norm_Usum_le {ω : E} (hω : ω ∈ pb.U) (ahat : T → ℝ) (t : T) :
    ‖pb.Usum ahat ω t‖ ≤ pb.G * |ahat t| := by
  unfold Usum
  rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_comm]
  gcongr
  exact pb.dg_bound ω hω _

omit [FiniteDimensional ℝ E] in
theorem integrable_Usum {ahat : T → ℝ} (ha : AdmissibleAdjoint pb.P ahat) {ω : E}
    (hω : ω ∈ pb.U) : Integrable (pb.Usum ahat ω) pb.P :=
  Integrable.mono' (ha.integrable.abs.const_mul pb.G) (aestronglyMeasurable_Usum ha ω)
    (Eventually.of_forall (norm_Usum_le hω ahat))

omit [FiniteDimensional ℝ E] in
theorem integrable_norm_Usum_sq {ahat : T → ℝ} (ha : AdmissibleAdjoint pb.P ahat) {ω : E}
    (hω : ω ∈ pb.U) : Integrable (fun t => ‖pb.Usum ahat ω t‖ ^ 2) pb.P := by
  refine Integrable.mono' (ha.sq_int.const_mul (pb.G ^ 2))
    ((aestronglyMeasurable_Usum ha ω).norm.pow 2) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have := norm_Usum_le hω ahat t
  calc ‖pb.Usum ahat ω t‖ ^ 2 ≤ (pb.G * |ahat t|) ^ 2 := by gcongr
    _ = pb.G ^ 2 * ahat t ^ 2 := by rw [mul_pow, sq_abs]

/-! ### Lemma C.1 -/

omit [FiniteDimensional ℝ E] in
/-- **Lemma C.1** (conditional mean of the hypergradient estimator):
`E_{B_g ∼ P^{⊗ n}}[∇̂F(ω)] = -E_P[∂_ω g_ω(z) â(x)]`. -/
theorem lemma_C1 {ahat : T → ℝ} (ha : AdmissibleAdjoint pb.P ahat) {ω : E} (hω : ω ∈ pb.U)
    {n : ℕ} (hn : 0 < n) :
    ∫ β, pb.gradEst ahat ω β ∂(Measure.pi fun _ : Fin n => pb.P) = pb.gradTilde ahat ω := by
  unfold gradEst
  rw [integral_smul, integral_finset_sum _ (fun l _ =>
    integrable_comp_eval (μ := fun _ : Fin n => pb.P) (integrable_Usum ha hω))]
  have : ∀ l : Fin n, ∫ β : Fin n → T, pb.Usum ahat ω (β l) ∂(Measure.pi fun _ => pb.P)
      = pb.gradTilde ahat ω := fun l =>
    integral_comp_eval (μ := fun _ : Fin n => pb.P) (aestronglyMeasurable_Usum ha ω)
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have : (1 / (n : ℝ)) * n = 1 := by field_simp
  rw [this, one_smul]

/-! ### Lemma C.2 -/

omit [FiniteDimensional ℝ E] in
/-- **Lemma C.2** (bias control, for a frozen adjoint estimate):
`‖∇̃F(ω) - ∇F(ω)‖² ≤ G² ‖â - a⋆_ω‖²_{L²(𝒳)}`. -/
theorem lemma_C2 {ahat : T → ℝ} (ha : AdmissibleAdjoint pb.P ahat) {ω : E} (hω : ω ∈ pb.U) :
    ‖pb.gradTilde ahat ω - pb.hyperGrad ω‖ ^ 2
      ≤ pb.G ^ 2 * ∫ t, (ahat t - pb.astar ω t) ^ 2 ∂pb.P := by
  have hast : AEStronglyMeasurable (pb.astar ω) pb.P :=
    ((pb.stronglyMeasurable_astar ω).mono pb.mX_le).aestronglyMeasurable
  have hd : AEStronglyMeasurable (fun t => ahat t - pb.astar ω t) pb.P := ha.meas.sub hast
  -- `∫ (â - a⋆)²` is finite: `a⋆` is bounded
  have hd2 : Integrable (fun t => (ahat t - pb.astar ω t) ^ 2) pb.P := by
    refine Integrable.mono' ((ha.sq_int.const_mul 2).add (integrable_const (2 * (pb.D + pb.B) ^ 2)))
      (hd.pow 2) ?_
    filter_upwards [pb.lemma_F3_a hω] with t ht
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : pb.astar ω t ^ 2 ≤ (pb.D + pb.B) ^ 2 := by
      rw [← sq_abs]; gcongr
    nlinarith [sq_nonneg (ahat t + pb.astar ω t)]
  have e : pb.gradTilde ahat ω - pb.hyperGrad ω
      = ∫ t, -((ahat t - pb.astar ω t) • pb.dg ω (pb.Z t)) ∂pb.P := by
    unfold gradTilde hyperGrad
    rw [sub_neg_eq_add, ← integral_add (integrable_Usum ha hω) (pb.integrable_astar_dg ω hω)]
    congr 1; funext t; simp only [Usum]; rw [sub_smul]; abel
  have hdabs : AEStronglyMeasurable (fun t => |ahat t - pb.astar ω t|) pb.P :=
    continuous_abs.comp_aestronglyMeasurable hd
  have hdint : Integrable (fun t => |ahat t - pb.astar ω t|) pb.P := by
    refine Integrable.mono' (hd2.add (integrable_const 1)) hdabs (Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_abs]
    nlinarith [sq_nonneg (|ahat t - pb.astar ω t| - 1), sq_abs (ahat t - pb.astar ω t)]
  have hnorm : ‖pb.gradTilde ahat ω - pb.hyperGrad ω‖
      ≤ pb.G * ∫ t, |ahat t - pb.astar ω t| ∂pb.P := by
    rw [e, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hdint.const_mul pb.G) (Eventually.of_forall fun t => ?_)
    rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (pb.dg_bound ω hω _) (abs_nonneg _)
  have hJ := sq_integral_abs_le hd hd2
  have h0 : 0 ≤ ‖pb.gradTilde ahat ω - pb.hyperGrad ω‖ := norm_nonneg _
  calc ‖pb.gradTilde ahat ω - pb.hyperGrad ω‖ ^ 2
      ≤ (pb.G * ∫ t, |ahat t - pb.astar ω t| ∂pb.P) ^ 2 := by gcongr
    _ = pb.G ^ 2 * (∫ t, |ahat t - pb.astar ω t| ∂pb.P) ^ 2 := by ring
    _ ≤ pb.G ^ 2 * ∫ t, (ahat t - pb.astar ω t) ^ 2 ∂pb.P := by gcongr

/-- Second inequality of Lemma C.2: with `â = -ĥ + b̂` and `a⋆ = -h⋆ + b⋆`,
`‖â - a⋆‖² ≤ 2‖ĥ - h⋆‖² + 2‖b̂ - b⋆‖²` (pointwise, hence in `L²`). -/
theorem adjoint_err_le (hhat bhat hst bst : ℝ) :
    ((-hhat + bhat) - (-hst + bst)) ^ 2 ≤ 2 * (hhat - hst) ^ 2 + 2 * (bhat - bst) ^ 2 := by
  have := add_sq_le_two_mul (-(hhat - hst)) (bhat - bst)
  calc ((-hhat + bhat) - (-hst + bst)) ^ 2 = (-(hhat - hst) + (bhat - bst)) ^ 2 := by ring
    _ ≤ 2 * (-(hhat - hst)) ^ 2 + 2 * (bhat - bst) ^ 2 := this
    _ = _ := by ring

/-! ### Lemma C.3 -/

section Variance

variable {n : ℕ}

/-- Variance of the mean of `n` i.i.d. centred `L²` vectors:
`E‖(1/n) Σ_l Φ(t_l)‖² = (1/n) E‖Φ‖²` when `E Φ = 0`. -/
theorem integral_norm_sq_mean {μ : Measure T} [IsProbabilityMeasure μ] {Φ : T → E}
    (hΦ : AEStronglyMeasurable Φ μ) (hΦ2 : Integrable (fun t => ‖Φ t‖ ^ 2) μ)
    (hmean : ∫ t, Φ t ∂μ = 0) (hn : 0 < n) :
    ∫ β, ‖(1 / (n : ℝ)) • ∑ l, Φ (β l)‖ ^ 2 ∂(Measure.pi fun _ : Fin n => μ)
      = 1 / n * ∫ t, ‖Φ t‖ ^ 2 ∂μ := by
  set Pn := Measure.pi fun _ : Fin n => μ
  have hΦint : Integrable Φ μ := by
    refine Integrable.mono' (hΦ2.add (integrable_const 1)) hΦ (Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖Φ t‖ - 1), norm_nonneg (Φ t)]
  have hmeas : ∀ l : Fin n, AEStronglyMeasurable (fun β : Fin n → T => Φ (β l)) Pn := fun l =>
    hΦ.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ l)
  -- pairwise integrals
  have hpair : ∀ l l' : Fin n, Integrable (fun β : Fin n → T => ⟪Φ (β l), Φ (β l')⟫) Pn := by
    intro l l'
    refine Integrable.mono' (((integrable_comp_eval (μ := fun _ : Fin n => μ) (i := l) hΦ2).add
      (integrable_comp_eval (μ := fun _ : Fin n => μ) (i := l') hΦ2)).div_const 2)
      ((hmeas l).inner (hmeas l')) (Eventually.of_forall fun β => ?_)
    calc ‖⟪Φ (β l), Φ (β l')⟫‖ ≤ ‖Φ (β l)‖ * ‖Φ (β l')‖ := norm_inner_le_norm _ _
      _ ≤ (‖Φ (β l)‖ ^ 2 + ‖Φ (β l')‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖Φ (β l)‖ - ‖Φ (β l')‖)]
  have hdiag : ∀ l : Fin n, ∫ β, ⟪Φ (β l), Φ (β l)⟫ ∂Pn = ∫ t, ‖Φ t‖ ^ 2 ∂μ := by
    intro l
    simp_rw [real_inner_self_eq_norm_sq]
    exact integral_comp_eval (μ := fun _ : Fin n => μ) hΦ2.aestronglyMeasurable
  have hlaw : ∀ j : Fin n, Pn.map (fun β : Fin n → T => β j) = μ := fun j =>
    (measurePreserving_eval (fun _ : Fin n => μ) j).map_eq
  have hoff : ∀ l l' : Fin n, l ≠ l' → ∫ β, ⟪Φ (β l), Φ (β l')⟫ ∂Pn = 0 := by
    intro l l' hll'
    set b := stdOrthonormalBasis ℝ E
    have hind : iIndepFun (fun (i : Fin n) (β : Fin n → T) => β i) Pn :=
      iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ => id) (fun _ => aemeasurable_id)
    have hind2 := hind.indepFun hll'
    have hexp : (fun β : Fin n → T => ⟪Φ (β l), Φ (β l')⟫)
        = fun β => ∑ i, ⟪b i, Φ (β l)⟫ * ⟪b i, Φ (β l')⟫ := by
      funext β
      rw [← b.sum_inner_mul_inner (Φ (β l)) (Φ (β l'))]
      congr 1; funext i; rw [real_inner_comm (b i) (Φ (β l))]
    have hcoord : ∀ i (x : E), |⟪b i, x⟫| ≤ ‖x‖ := fun i x => by
      calc |⟪b i, x⟫| ≤ ‖b i‖ * ‖x‖ := abs_real_inner_le_norm _ _
        _ = ‖x‖ := by rw [b.orthonormal.1 i, one_mul]
    rw [hexp, integral_finset_sum]
    · refine Finset.sum_eq_zero fun i _ => ?_
      have hφ : AEMeasurable (fun t => ⟪b i, Φ t⟫) μ :=
        ((continuous_const.inner continuous_id).comp_aestronglyMeasurable hΦ).aemeasurable
      have hi := hind2.comp₀ (φ := fun t => ⟪b i, Φ t⟫) (ψ := fun t => ⟪b i, Φ t⟫)
        (measurable_pi_apply l).aemeasurable (measurable_pi_apply l').aemeasurable
        (by rw [hlaw]; exact hφ) (by rw [hlaw]; exact hφ)
      have h0 : ∫ β : Fin n → T, ⟪b i, Φ (β l)⟫ ∂Pn = 0 :=
        (integral_comp_eval (μ := fun _ : Fin n => μ) (i := l) (f := fun t => ⟪b i, Φ t⟫)
          ((continuous_const.inner continuous_id).comp_aestronglyMeasurable hΦ)).trans
          (by rw [integral_inner hΦint, hmean, inner_zero_right])
      have := hi.integral_fun_mul_eq_mul_integral
        ((continuous_const.inner continuous_id).comp_aestronglyMeasurable (hmeas l))
        ((continuous_const.inner continuous_id).comp_aestronglyMeasurable (hmeas l'))
      simp only [Function.comp_def] at this
      rw [this, h0, zero_mul]
    · intro i _
      refine Integrable.mono' (((integrable_comp_eval (μ := fun _ : Fin n => μ) (i := l) hΦ2).add
        (integrable_comp_eval (μ := fun _ : Fin n => μ) (i := l') hΦ2)))
        (((continuous_const.inner continuous_id).comp_aestronglyMeasurable (hmeas l)).mul
          ((continuous_const.inner continuous_id).comp_aestronglyMeasurable (hmeas l')))
        (Eventually.of_forall fun β => ?_)
      simp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := hcoord i (Φ (β l))
      have h2 := hcoord i (Φ (β l'))
      nlinarith [abs_nonneg ⟪b i, Φ (β l)⟫, abs_nonneg ⟪b i, Φ (β l')⟫,
        sq_nonneg (‖Φ (β l)‖ - ‖Φ (β l')‖), norm_nonneg (Φ (β l)), norm_nonneg (Φ (β l'))]
  -- expand the square
  have hsq : ∀ β : Fin n → T, ‖(1 / (n : ℝ)) • ∑ l, Φ (β l)‖ ^ 2
      = (1 / (n : ℝ)) ^ 2 * ∑ l, ∑ l', ⟪Φ (β l), Φ (β l')⟫ := by
    intro β
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq,
      sum_inner]
    simp_rw [inner_sum]
  simp_rw [hsq]
  rw [integral_const_mul, integral_finset_sum _ (fun l _ => integrable_finset_sum _
    (fun l' _ => hpair l l'))]
  have : ∀ l : Fin n, ∫ β, ∑ l', ⟪Φ (β l), Φ (β l')⟫ ∂Pn = ∫ t, ‖Φ t‖ ^ 2 ∂μ := by
    intro l
    rw [integral_finset_sum _ (fun l' _ => hpair l l')]
    rw [Finset.sum_eq_single l]
    · exact hdiag l
    · intro l' _ hl'; exact hoff l l' (Ne.symm hl')
    · intro h; exact absurd (Finset.mem_univ l) h
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- `E‖V - E V‖² ≤ E‖V‖²`. -/
theorem integral_norm_sub_mean_sq_le {μ : Measure T} [IsProbabilityMeasure μ] {V : T → E}
    (hV : Integrable V μ) (hV2 : Integrable (fun t => ‖V t‖ ^ 2) μ) :
    ∫ t, ‖V t - ∫ s, V s ∂μ‖ ^ 2 ∂μ ≤ ∫ t, ‖V t‖ ^ 2 ∂μ := by
  set m := ∫ s, V s ∂μ
  have e : ∀ t, ‖V t - m‖ ^ 2 = ‖V t‖ ^ 2 - 2 * ⟪V t, m⟫ + ‖m‖ ^ 2 := fun t => norm_sub_sq_real _ _
  simp_rw [e]
  have hi : Integrable (fun t => ⟪V t, m⟫) μ := hV.inner_const m
  have i1 : Integrable (fun t => ‖V t‖ ^ 2 - 2 * ⟪V t, m⟫) μ := hV2.sub (hi.const_mul 2)
  have hI : ∫ a, ⟪V a, m⟫ ∂μ = ‖m‖ ^ 2 := by
    rw [show (fun a => ⟪V a, m⟫) = fun a => ⟪m, V a⟫ from funext fun a => real_inner_comm _ _,
      integral_inner hV, real_inner_self_eq_norm_sq]
  rw [integral_add i1 (integrable_const _), integral_sub hV2 (hi.const_mul 2),
    integral_const_mul, hI, integral_const]
  simp only [measureReal_univ_eq_one, one_smul]
  nlinarith [sq_nonneg ‖m‖]

/-- **Lemma C.3** (variance control, for a frozen adjoint estimate):
`E_{B_g}‖∇̂F(ω) - ∇̃F(ω)‖² ≤ (G²/n_g) ‖â‖²_{L²} ≤ (2G²/n_g)(‖â - a⋆_ω‖²_{L²} + (D+B)²)`. -/
theorem lemma_C3 {ahat : T → ℝ} (ha : AdmissibleAdjoint pb.P ahat) {ω : E} (hω : ω ∈ pb.U)
    (hn : 0 < n) :
    ∫ β, ‖pb.gradEst ahat ω β - pb.gradTilde ahat ω‖ ^ 2 ∂(Measure.pi fun _ : Fin n => pb.P)
      ≤ 2 * pb.G ^ 2 / n * (∫ t, (ahat t - pb.astar ω t) ^ 2 ∂pb.P + (pb.D + pb.B) ^ 2) := by
  set m := pb.gradTilde ahat ω
  set Φ : T → E := fun t => pb.Usum ahat ω t - m
  have hUint := integrable_Usum ha hω
  have hU2 := integrable_norm_Usum_sq ha hω
  have hΦ : AEStronglyMeasurable Φ pb.P := (aestronglyMeasurable_Usum ha ω).sub
    aestronglyMeasurable_const
  have hΦ2 : Integrable (fun t => ‖Φ t‖ ^ 2) pb.P := by
    refine Integrable.mono' ((hU2.const_mul 2).add (integrable_const (2 * ‖m‖ ^ 2)))
      (hΦ.norm.pow 2) (Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := norm_add_sq_le_two_mul (pb.Usum ahat ω t) (-m)
    simp only [Φ, ← sub_eq_add_neg, norm_neg] at this ⊢
    linarith
  have hmean : ∫ t, Φ t ∂pb.P = 0 := by
    simp only [Φ]
    rw [integral_sub hUint (integrable_const _), integral_const]; simp [m, gradTilde]
  have hrew : ∀ β : Fin n → T, pb.gradEst ahat ω β - m = (1 / (n : ℝ)) • ∑ l, Φ (β l) := by
    intro β
    unfold gradEst
    simp only [Φ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_sub]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have : (1 / (n : ℝ)) * n = 1 := by field_simp
    rw [this, one_smul]
  simp_rw [hrew]
  rw [integral_norm_sq_mean hΦ hΦ2 hmean hn]
  -- `E‖Φ‖² ≤ E‖U‖² ≤ G² E â² ≤ 2G²(‖â - a⋆‖² + (D+B)²)`
  have h1 : ∫ t, ‖Φ t‖ ^ 2 ∂pb.P ≤ ∫ t, ‖pb.Usum ahat ω t‖ ^ 2 ∂pb.P :=
    integral_norm_sub_mean_sq_le hUint hU2
  have h2 : ∫ t, ‖pb.Usum ahat ω t‖ ^ 2 ∂pb.P ≤ pb.G ^ 2 * ∫ t, ahat t ^ 2 ∂pb.P := by
    rw [← integral_const_mul]
    refine integral_mono hU2 (ha.sq_int.const_mul _) fun t => ?_
    have := norm_Usum_le hω ahat t
    calc ‖pb.Usum ahat ω t‖ ^ 2 ≤ (pb.G * |ahat t|) ^ 2 := by gcongr
      _ = pb.G ^ 2 * ahat t ^ 2 := by rw [mul_pow, sq_abs]
  have hast : AEStronglyMeasurable (pb.astar ω) pb.P :=
    ((pb.stronglyMeasurable_astar ω).mono pb.mX_le).aestronglyMeasurable
  have hd2 : Integrable (fun t => (ahat t - pb.astar ω t) ^ 2) pb.P := by
    refine Integrable.mono' ((ha.sq_int.const_mul 2).add (integrable_const (2 * (pb.D + pb.B) ^ 2)))
      ((ha.meas.sub hast).pow 2) ?_
    filter_upwards [pb.lemma_F3_a hω] with t ht
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : pb.astar ω t ^ 2 ≤ (pb.D + pb.B) ^ 2 := by rw [← sq_abs]; gcongr
    nlinarith [sq_nonneg (ahat t + pb.astar ω t)]
  have h3 : ∫ t, ahat t ^ 2 ∂pb.P
      ≤ 2 * (∫ t, (ahat t - pb.astar ω t) ^ 2 ∂pb.P + (pb.D + pb.B) ^ 2) := by
    have : ∫ t, ahat t ^ 2 ∂pb.P ≤ ∫ t, (2 * (ahat t - pb.astar ω t) ^ 2
        + 2 * (pb.D + pb.B) ^ 2) ∂pb.P := by
      apply integral_mono_ae ha.sq_int ((hd2.const_mul 2).add (integrable_const _))
      filter_upwards [pb.lemma_F3_a hω] with t ht
      have h1 : pb.astar ω t ^ 2 ≤ (pb.D + pb.B) ^ 2 := by rw [← sq_abs]; gcongr
      have := add_sq_le_two_mul (ahat t - pb.astar ω t) (pb.astar ω t)
      rw [sub_add_cancel] at this
      show ahat t ^ 2 ≤ 2 * (ahat t - pb.astar ω t) ^ 2 + 2 * (pb.D + pb.B) ^ 2
      linarith
    rw [integral_add (hd2.const_mul 2) (integrable_const _), integral_const_mul,
      integral_const] at this
    simp only [measureReal_univ_eq_one, smul_eq_mul, one_mul] at this
    linarith
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hG2 : 0 ≤ pb.G ^ 2 := sq_nonneg _
  calc 1 / (n : ℝ) * ∫ t, ‖Φ t‖ ^ 2 ∂pb.P
      ≤ 1 / n * (pb.G ^ 2 * (2 * (∫ t, (ahat t - pb.astar ω t) ^ 2 ∂pb.P
          + (pb.D + pb.B) ^ 2))) := by
        gcongr
        calc _ ≤ _ := h1
          _ ≤ _ := h2
          _ ≤ _ := by gcongr
    _ = _ := by ring

end Variance

end BilevelLS

end BilevelNTK
