/-
# Lemmas E.1 and E.2: the two-layer ReLU network and its tangent kernels

* `fNN`: the network (5), `f_θ(x) = m^{-1/2} Σ_i v_i σ(ũ_iᵀ x̃) + a`, with `augment x = x̃`.
* `mirrored`, `fNN_mirrored`: the mirrored initialization; the output is exactly `0` there.
* `paramGrad`, `Km`, `Km_eq`: the parameter gradient and the finite-width NTK, Equations (32)
  and (34).
* `stdGauss`, `KNTK`: the infinite-width NTK (36) as a Gaussian expectation.
* `truncated`: the truncated estimator (7) of Definition E.24.

Main results
* `lemma_E1`: Lemma E.1.
* `lemma_E2`: Lemma E.2, `|K^NTK(x, x')| ≤ (p + 2)(A² + 1) + 1`.
-/
import BilevelNTK.NNvsNTK
import BilevelNTK.Hypergradient
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi

open scoped Matrix
open Matrix MeasureTheory ProbabilityTheory Set

noncomputable section

namespace BilevelNTK

/-! ## Architecture -/

/-- ReLU `σ(z) = max(z, 0)`. -/
def relu (z : ℝ) : ℝ := max z 0

/-- The convention `σ'(z) = 1_{z > 0}`. -/
def relu' (z : ℝ) : ℝ := if 0 < z then 1 else 0

theorem relu_nonneg (z : ℝ) : 0 ≤ relu z := le_max_right _ _

theorem abs_relu_le (z : ℝ) : |relu z| ≤ |z| := by
  unfold relu; rcases le_total z 0 with h | h
  · rw [max_eq_right h, abs_zero]; exact abs_nonneg _
  · rw [max_eq_left h]

theorem relu'_nonneg (z : ℝ) : 0 ≤ relu' z := by unfold relu'; split_ifs <;> norm_num

theorem relu'_le_one (z : ℝ) : relu' z ≤ 1 := by unfold relu'; split_ifs <;> norm_num

/-- `σ(z) = σ'(z) z`. -/
theorem relu_eq (z : ℝ) : relu z = relu' z * z := by
  unfold relu relu'; split_ifs with h
  · rw [max_eq_left h.le, one_mul]
  · push_neg at h; rw [max_eq_right h, zero_mul]

/-- Augmented input `x̃ = (x, 1) ∈ ℝ^{p+1}`. -/
def augment {p : ℕ} (x : Fin p → ℝ) : Fin (p + 1) → ℝ := Fin.snoc x 1

theorem nsq_augment {p : ℕ} (x : Fin p → ℝ) : nsq (augment x) = nsq x + 1 := by
  unfold nsq augment dotProduct
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Parameters `θ = (v, ũ, a)` of a width-`m` network on `ℝ^p` (the neuron biases `b_i` are the
last coordinate of the augmented inner weights `ũ_i = (u_i, b_i)`). -/
structure Params (m p : ℕ) where
  v : Fin m → ℝ
  u : Fin m → Fin (p + 1) → ℝ
  a : ℝ

/-- The two-layer ReLU network (5)/(31). -/
def fNN {m p : ℕ} (θ : Params m p) (x : Fin p → ℝ) : ℝ :=
  1 / Real.sqrt m * ∑ i, θ.v i * relu (θ.u i ⬝ᵥ augment x) + θ.a

/-- **Mirrored initialization**: from `k` Gaussian draws `(v_i, ũ_i)` build a width-`2k` network
with `ũ_{i+k} = ũ_i`, `v_{i+k} = -v_i` and `a = 0`. -/
def mirrored {k p : ℕ} (v : Fin k → ℝ) (u : Fin k → Fin (p + 1) → ℝ) : Params (k + k) p where
  v := Fin.append v (fun i => -v i)
  u := Fin.append u u
  a := 0

/-- Under the mirrored initialization the network output is exactly zero. -/
theorem fNN_mirrored {k p : ℕ} (v : Fin k → ℝ) (u : Fin k → Fin (p + 1) → ℝ) (x : Fin p → ℝ) :
    fNN (mirrored v u) x = 0 := by
  unfold fNN mirrored
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, neg_mul, Finset.sum_neg_distrib,
    add_neg_cancel, mul_zero, add_zero]

/-! ## Finite-width NTK -/

/-- The parameter gradient `∂_θ f_θ(x)` (with `σ' = 1_{(0,∞)}`): components
`∂_{v_i} = m^{-1/2} σ(ũ_iᵀ x̃)`, `∂_{ũ_i} = m^{-1/2} v_i σ'(ũ_iᵀ x̃) x̃`, `∂_a = 1`. -/
def paramGrad {m p : ℕ} (θ : Params m p) (x : Fin p → ℝ) :
    (Fin m → ℝ) × (Fin m → Fin (p + 1) → ℝ) × ℝ :=
  (fun i => 1 / Real.sqrt m * relu (θ.u i ⬝ᵥ augment x),
   fun i => (1 / Real.sqrt m * θ.v i * relu' (θ.u i ⬝ᵥ augment x)) • augment x,
   1)

/-- The finite-width NTK (32): the Euclidean inner product of parameter gradients. -/
def Km {m p : ℕ} (θ : Params m p) (x x' : Fin p → ℝ) : ℝ :=
  (paramGrad θ x).1 ⬝ᵥ (paramGrad θ x').1
    + ∑ i, (paramGrad θ x).2.1 i ⬝ᵥ (paramGrad θ x').2.1 i + (paramGrad θ x).2.2 * (paramGrad θ x').2.2

/-- **Equation (34)**: the closed form of the finite-width NTK. -/
theorem Km_eq {m p : ℕ} (hm : 0 < m) (θ : Params m p) (x x' : Fin p → ℝ) :
    Km θ x x' = 1 / m * ∑ i, relu (θ.u i ⬝ᵥ augment x) * relu (θ.u i ⬝ᵥ augment x')
      + 1 / m * ∑ i, θ.v i ^ 2 * relu' (θ.u i ⬝ᵥ augment x) * relu' (θ.u i ⬝ᵥ augment x')
          * (augment x ⬝ᵥ augment x') + 1 := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hmr.le
  have hinv : (1 / Real.sqrt m) * (1 / Real.sqrt m) = 1 / m := by
    rw [div_mul_div_comm, one_mul, hs]
  unfold Km paramGrad
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_one]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  congr 1
  · simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hinv]; ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hinv]; ring

/-! ## Infinite-width NTK -/

/-- The standard Gaussian `N(0, I_{p+1})` on `ℝ^{p+1}`. -/
def stdGauss (p : ℕ) : Measure (Fin (p + 1) → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance (p : ℕ) : IsProbabilityMeasure (stdGauss p) := by unfold stdGauss; infer_instance

/-- The infinite-width NTK (36):
`K^NTK(x, x') = E_ũ[σ(ũᵀx̃)σ(ũᵀx̃')] + E_ũ[σ'(ũᵀx̃)σ'(ũᵀx̃')] x̃ᵀx̃' + 1`. -/
def KNTK {p : ℕ} (x x' : Fin p → ℝ) : ℝ :=
  ∫ u, relu (u ⬝ᵥ augment x) * relu (u ⬝ᵥ augment x') ∂stdGauss p
    + (∫ u, relu' (u ⬝ᵥ augment x) * relu' (u ⬝ᵥ augment x') ∂stdGauss p)
        * (augment x ⬝ᵥ augment x') + 1

theorem KNTK_symm {p : ℕ} (x x' : Fin p → ℝ) : KNTK x x' = KNTK x' x := by
  unfold KNTK
  simp_rw [mul_comm (relu (_ ⬝ᵥ augment x)), mul_comm (relu' (_ ⬝ᵥ augment x)),
    dotProduct_comm (augment x)]

theorem integral_sq_gaussianReal : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_of_integral_eq_zero (μ := gaussianReal 0 1) (X := fun x => x)
    aemeasurable_id (by simp [integral_id_gaussianReal (μ := 0) (v := 1)])
  rw [← h]
  simp [variance_fun_id_gaussianReal (μ := 0) (v := 1)]

theorem integrable_sq_gaussianReal : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
  have := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  simpa using this

/-- `E‖ũ‖² = p + 1` for `ũ ∼ N(0, I_{p+1})`. -/
theorem integral_nsq_stdGauss (p : ℕ) : ∫ u, nsq u ∂stdGauss p = p + 1 := by
  unfold stdGauss
  simp_rw [nsq_eq_sum]
  rw [integral_finset_sum _ (fun i _ => integrable_comp_eval (μ := fun _ => gaussianReal 0 1)
    integrable_sq_gaussianReal)]
  have : ∀ i : Fin (p + 1), ∫ u, u i ^ 2 ∂(Measure.pi fun _ => gaussianReal 0 1) = 1 := fun i =>
    (integral_comp_eval (μ := fun _ : Fin (p + 1) => gaussianReal 0 1) (i := i) (f := fun x => x ^ 2)
      integrable_sq_gaussianReal.aestronglyMeasurable).trans integral_sq_gaussianReal
  simp [this]

theorem integrable_nsq_stdGauss (p : ℕ) : Integrable (fun u => nsq u) (stdGauss p) := by
  unfold stdGauss
  simp_rw [nsq_eq_sum]
  exact integrable_finset_sum _ fun i _ => integrable_comp_eval (μ := fun _ => gaussianReal 0 1)
    integrable_sq_gaussianReal

/-- **Lemma E.2** (boundedness of `K^NTK`): if `‖x‖, ‖x'‖ ≤ A` then
`|K^NTK(x, x')| ≤ κ^NTK := (p + 2)(A² + 1) + 1`. -/
theorem lemma_E2 {p : ℕ} {A : ℝ} {x x' : Fin p → ℝ} (hx : nsq x ≤ A ^ 2) (hx' : nsq x' ≤ A ^ 2) :
    |KNTK x x'| ≤ (p + 2) * (A ^ 2 + 1) + 1 := by
  set y := augment x
  set y' := augment x'
  have hy : nsq y ≤ A ^ 2 + 1 := by rw [nsq_augment]; linarith
  have hy' : nsq y' ≤ A ^ 2 + 1 := by rw [nsq_augment]; linarith
  have hyy : vnorm y * vnorm y' ≤ A ^ 2 + 1 := by
    have h1 : vnorm y ≤ Real.sqrt (A ^ 2 + 1) := Real.sqrt_le_sqrt hy
    have h2 : vnorm y' ≤ Real.sqrt (A ^ 2 + 1) := Real.sqrt_le_sqrt hy'
    calc vnorm y * vnorm y' ≤ Real.sqrt (A ^ 2 + 1) * Real.sqrt (A ^ 2 + 1) :=
          mul_le_mul h1 h2 (vnorm_nonneg _) (Real.sqrt_nonneg _)
      _ = A ^ 2 + 1 := Real.mul_self_sqrt (by positivity)
  have habs : ∀ a b : Fin (p + 1) → ℝ, |a ⬝ᵥ b| ≤ vnorm a * vnorm b := by
    intro a b
    rw [abs_le]; constructor
    · have := dot_le_vnorm (-a) b
      rw [neg_dotProduct, vnorm_neg] at this; linarith
    · exact dot_le_vnorm a b
  -- first term
  have hpt : ∀ u, |relu (u ⬝ᵥ y) * relu (u ⬝ᵥ y')| ≤ nsq u * (A ^ 2 + 1) := by
    intro u
    rw [abs_mul]
    calc |relu (u ⬝ᵥ y)| * |relu (u ⬝ᵥ y')| ≤ |u ⬝ᵥ y| * |u ⬝ᵥ y'| :=
          mul_le_mul (abs_relu_le _) (abs_relu_le _) (abs_nonneg _) (abs_nonneg _)
      _ ≤ (vnorm u * vnorm y) * (vnorm u * vnorm y') :=
          mul_le_mul (habs _ _) (habs _ _) (abs_nonneg _) (by have := vnorm_nonneg u; have := vnorm_nonneg y; positivity)
      _ = vnorm u ^ 2 * (vnorm y * vnorm y') := by ring
      _ ≤ nsq u * (A ^ 2 + 1) := by rw [vnorm_sq]; exact mul_le_mul_of_nonneg_left hyy (nsq_nonneg u)
  have hI1 : |∫ u, relu (u ⬝ᵥ y) * relu (u ⬝ᵥ y') ∂stdGauss p| ≤ (p + 1) * (A ^ 2 + 1) := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ u, relu (u ⬝ᵥ y) * relu (u ⬝ᵥ y') ∂stdGauss p‖
        ≤ ∫ u, nsq u * (A ^ 2 + 1) ∂stdGauss p :=
          norm_integral_le_of_norm_le ((integrable_nsq_stdGauss p).mul_const _)
            (Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hpt u)
      _ = (p + 1) * (A ^ 2 + 1) := by rw [integral_mul_const, integral_nsq_stdGauss]
  -- second term
  have hI2 : |∫ u, relu' (u ⬝ᵥ y) * relu' (u ⬝ᵥ y') ∂stdGauss p| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ u, relu' (u ⬝ᵥ y) * relu' (u ⬝ᵥ y') ∂stdGauss p‖ ≤ ∫ _u, (1 : ℝ) ∂stdGauss p :=
          norm_integral_le_of_norm_le (integrable_const _) (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (relu'_nonneg _),
              abs_of_nonneg (relu'_nonneg _)]
            exact mul_le_one₀ (relu'_le_one _) (relu'_nonneg _) (relu'_le_one _))
      _ = 1 := by simp
  have hdot : |y ⬝ᵥ y'| ≤ A ^ 2 + 1 := (habs y y').trans hyy
  unfold KNTK
  calc |_ + _ * (y ⬝ᵥ y') + 1| ≤ |∫ u, relu (u ⬝ᵥ y) * relu (u ⬝ᵥ y') ∂stdGauss p|
        + |∫ u, relu' (u ⬝ᵥ y) * relu' (u ⬝ᵥ y') ∂stdGauss p| * |y ⬝ᵥ y'| + 1 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_one]
        gcongr
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
    _ ≤ (p + 1) * (A ^ 2 + 1) + 1 * (A ^ 2 + 1) + 1 := by
        gcongr
    _ = (p + 2) * (A ^ 2 + 1) + 1 := by ring

/-- **Lemma E.1**: `|f⋆| ≤ B` a.e. — this is `BilevelLS.lemma_F3_b` (`b⋆ = f⋆`). -/
theorem lemma_E1 {E T 𝒳 𝒵 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace T] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] (pb : BilevelLS E T 𝒳 𝒵) :
    ∀ᵐ t ∂pb.P, |pb.bstar t| ≤ pb.B := pb.lemma_F3_b

/-! ## Truncated estimators -/

/-- **Definition E.24 / Equation (7)**: the truncated predictor `f̃ = f · 1_E`, set to zero
outside the good event `E` (an event on the data/initialization space `S`). -/
def truncated {S X : Type*} (E : Set S) (f : S → X → ℝ) (s : S) (x : X) : ℝ :=
  E.indicator (fun s => f s x) s

theorem truncated_of_mem {S X : Type*} {E : Set S} {f : S → X → ℝ} {s : S} (hs : s ∈ E) (x : X) :
    truncated E f s x = f s x := by simp [truncated, hs]

theorem truncated_of_not_mem {S X : Type*} {E : Set S} {f : S → X → ℝ} {s : S} (hs : s ∉ E)
    (x : X) : truncated E f s x = 0 := by simp [truncated, hs]

end BilevelNTK
