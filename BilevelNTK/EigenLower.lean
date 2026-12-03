/-
# Lemmas E.7–E.9 and Corollary E.10: the smallest eigenvalue of the NTK Gram matrix

The Gaussian polar decomposition (`GaussianPolar`) and Lemma E.6, taken from [55, Lemma 7], are
hypotheses. The two remaining terms of (37) are shown to be positive semi-definite directly, as
sums of squares (`gram_quad_ge`). `xhat x = x̃/‖x̃‖` is the normalization map `ϕ`.

Main results
* `lemma_E7`: Lemma E.7, `λ₀ ≥ C(1 + g(ε))⁻³ ε⁴`.
* `le_lamMin_of_coercive`: coercivity gives a lower bound on the smallest eigenvalue.
* `lemma_E8_antipodal`, `lemma_E8_det`, `lemma_E8_density`, `lemma_E8_union`, `lemma_E8_eps`: the
  deterministic steps of Lemma E.8 (antipodal pairs, Jacobian of `ϕ`, density bound, union bound,
  choice of `ε`).
* `lemma_E9`: Lemma E.9.
* `corollary_E10`: Corollary E.10 (the algebra, with an explicit constant; the probabilistic form
  is `corollary_E10_prob` in `EndToEnd.lean`).
-/
import BilevelNTK.Network
import BilevelNTK.Auxiliary2
import Mathlib.LinearAlgebra.Matrix.SchurComplement

open scoped Matrix
open Matrix MeasureTheory ProbabilityTheory Set Real

noncomputable section

namespace BilevelNTK

/-! ## Quadratic form of the NTK Gram matrix -/

theorem measurable_relu : Measurable relu := (continuous_id.max continuous_const).measurable

theorem measurable_relu' : Measurable relu' :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const

/-- `Σ_{ij} c_i c_j ∫ f_i f_j = ∫ (Σ_i c_i f_i)²`. -/
theorem quad_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    (f : Fin n → Ω → ℝ) (hf : ∀ i j, Integrable (fun ω => f i ω * f j ω) μ) (c : Fin n → ℝ) :
    ∑ i, ∑ j, c i * c j * ∫ ω, f i ω * f j ω ∂μ = ∫ ω, (∑ i, c i * f i ω) ^ 2 ∂μ := by
  have e : ∀ ω, (∑ i, c i * f i ω) ^ 2 = ∑ i, ∑ j, c i * c j * (f i ω * f j ω) := by
    intro ω; rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => (hf i j).const_mul _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => (hf i j).const_mul _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]

theorem abs_dot_le_vnorm {k : ℕ} (a b : Fin k → ℝ) : |a ⬝ᵥ b| ≤ vnorm a * vnorm b := by
  rw [abs_le]; constructor
  · have := dot_le_vnorm (-a) b
    rw [neg_dotProduct, vnorm_neg] at this; linarith
  · exact dot_le_vnorm a b

theorem integrable_relu_mul {p : ℕ} (y y' : Fin (p + 1) → ℝ) :
    Integrable (fun u => relu (u ⬝ᵥ y) * relu (u ⬝ᵥ y')) (stdGauss p) := by
  refine Integrable.mono' ((integrable_nsq_stdGauss p).mul_const (vnorm y * vnorm y')) ?_ ?_
  · exact ((measurable_relu.comp (continuous_id.dotProduct continuous_const).measurable).mul
      (measurable_relu.comp (continuous_id.dotProduct continuous_const).measurable)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc |relu (u ⬝ᵥ y)| * |relu (u ⬝ᵥ y')| ≤ |u ⬝ᵥ y| * |u ⬝ᵥ y'| :=
          mul_le_mul (abs_relu_le _) (abs_relu_le _) (abs_nonneg _) (abs_nonneg _)
      _ ≤ (vnorm u * vnorm y) * (vnorm u * vnorm y') :=
          mul_le_mul (abs_dot_le_vnorm _ _) (abs_dot_le_vnorm _ _) (abs_nonneg _)
            (by have := vnorm_nonneg u; have := vnorm_nonneg y; positivity)
      _ = nsq u * (vnorm y * vnorm y') := by rw [← vnorm_sq]; ring

theorem integrable_relu'_mul {p : ℕ} (y y' : Fin (p + 1) → ℝ) :
    Integrable (fun u => relu' (u ⬝ᵥ y) * relu' (u ⬝ᵥ y')) (stdGauss p) := by
  refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun u => ?_)
  · exact ((measurable_relu'.comp (continuous_id.dotProduct continuous_const).measurable).mul
      (measurable_relu'.comp (continuous_id.dotProduct continuous_const).measurable)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (relu'_nonneg _), abs_of_nonneg (relu'_nonneg _)]
    exact mul_le_one₀ (relu'_le_one _) (relu'_nonneg _) (relu'_le_one _)

/-- The quadratic form of the NTK Gram matrix dominates its first (`σσ`) term:
`cᵀ K^NTK c ≥ E_ũ[(Σ_i c_i σ(ũᵀ x̃_i))²]`. -/
theorem gram_quad_ge {p n : ℕ} (xs : Fin n → Fin p → ℝ) (c : Fin n → ℝ) :
    ∫ u, (∑ i, c i * relu (u ⬝ᵥ augment (xs i))) ^ 2 ∂stdGauss p
      ≤ c ⬝ᵥ (gram KNTK xs *ᵥ c) := by
  set y : Fin n → Fin (p + 1) → ℝ := fun i => augment (xs i)
  have hquad : c ⬝ᵥ (gram KNTK xs *ᵥ c) = ∑ i, ∑ j, c i * c j * KNTK (xs i) (xs j) := by
    unfold dotProduct mulVec
    simp only [gram, Matrix.of_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hquad]
  have h1 := quad_integral (μ := stdGauss p) (fun i u => relu (u ⬝ᵥ y i))
    (fun i j => integrable_relu_mul (y i) (y j)) c
  -- the `σ'σ'` term is a sum of squares
  have h2 : 0 ≤ ∑ i, ∑ j, c i * c j * ((∫ u, relu' (u ⬝ᵥ y i) * relu' (u ⬝ᵥ y j) ∂stdGauss p)
      * (y i ⬝ᵥ y j)) := by
    have e : ∑ i, ∑ j, c i * c j * ((∫ u, relu' (u ⬝ᵥ y i) * relu' (u ⬝ᵥ y j) ∂stdGauss p)
        * (y i ⬝ᵥ y j))
        = ∑ k, ∑ i, ∑ j, (c i * y i k) * (c j * y j k) *
            ∫ u, relu' (u ⬝ᵥ y i) * relu' (u ⬝ᵥ y j) ∂stdGauss p := by
      calc _ = ∑ i, ∑ j, ∑ k, (c i * y i k) * (c j * y j k) *
            ∫ u, relu' (u ⬝ᵥ y i) * relu' (u ⬝ᵥ y j) ∂stdGauss p := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp only [dotProduct]
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ i, ∑ k, ∑ j, (c i * y i k) * (c j * y j k) *
            ∫ u, relu' (u ⬝ᵥ y i) * relu' (u ⬝ᵥ y j) ∂stdGauss p :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [e]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [quad_integral (μ := stdGauss p) (fun i u => relu' (u ⬝ᵥ y i))
      (fun i j => integrable_relu'_mul (y i) (y j)) (fun i => c i * y i k)]
    exact integral_nonneg fun u => sq_nonneg _
  have h3 : 0 ≤ (∑ i, c i) ^ 2 := sq_nonneg _
  have e2 : ∑ i, ∑ j, c i * c j * KNTK (xs i) (xs j)
      = ∑ i, ∑ j, c i * c j * ∫ u, relu (u ⬝ᵥ y i) * relu (u ⬝ᵥ y j) ∂stdGauss p
        + ∑ i, ∑ j, c i * c j * ((∫ u, relu' (u ⬝ᵥ y i) * relu' (u ⬝ᵥ y j) ∂stdGauss p)
            * (y i ⬝ᵥ y j)) + (∑ i, c i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [KNTK, y]; ring
  rw [e2, h1]
  linarith

/-! ## Lemma E.7 -/

/-- **Gaussian polar decomposition** (`ũ = r w`, `r = ‖ũ‖` independent of `w ∼ U(S^p)`,
`E[r²] = p + 1`), in the form used in the proof of Lemma E.7: for every nonnegative measurable
function that is positively homogeneous of degree 2, `E_ũ[h(ũ)] = (p+1) E_w[h(w)]`. This classical
fact is kept as a hypothesis about the uniform measure `σS` on the sphere. -/
def GaussianPolar (p : ℕ) (σS : Measure (Fin (p + 1) → ℝ)) : Prop :=
  ∀ h : (Fin (p + 1) → ℝ) → ℝ, Measurable h → (∀ r : ℝ, 0 < r → ∀ u, h (r • u) = r ^ 2 * h u) →
    (∀ u, 0 ≤ h u) → ∫ u, h u ∂stdGauss p = (p + 1) * ∫ w, h w ∂σS

/-- The normalized augmented inputs `x̂_i = x̃_i/‖x̃_i‖ ∈ S^p` (Equation (40)). -/
def xhat {p : ℕ} (x : Fin p → ℝ) : Fin (p + 1) → ℝ := (vnorm (augment x))⁻¹ • augment x

theorem one_le_vnorm_augment {p : ℕ} (x : Fin p → ℝ) : 1 ≤ vnorm (augment x) := by
  rw [vnorm, nsq_augment]
  exact Real.one_le_sqrt.2 (by linarith [nsq_nonneg x])

theorem relu_smul_pos {a z : ℝ} (ha : 0 ≤ a) : relu (a * z) = a * relu z := by
  unfold relu
  rcases le_total z 0 with h | h
  · rw [max_eq_right h, max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha h), mul_zero]
  · rw [max_eq_left h, max_eq_left (mul_nonneg ha h)]

/-- **Lemma E.7** (deterministic lower bound on `λ₀`). Assume the Gaussian polar decomposition
and that Lemma E.6 of [55] holds for the normalized dataset, in the form
`∫ (Σ_i c_i √(p+1) σ(wᵀ x̂_i))² dσS(w) ≥ λ ‖c‖²` with `λ = C(1+g(ε))⁻³ε⁴ ≥ 0`. Then the NTK Gram
matrix is `λ`-coercive, i.e. `λ₀ ≥ C(1 + g(ε))⁻³ ε⁴`. -/
theorem lemma_E7 {p n : ℕ} (xs : Fin n → Fin p → ℝ) {σS : Measure (Fin (p + 1) → ℝ)}
    (hpolar : GaussianPolar p σS) {lam : ℝ} (hlam : 0 ≤ lam)
    (hE6 : ∀ c : Fin n → ℝ, lam * nsq c
      ≤ ∫ w, (∑ i, c i * (sqrt (p + 1) * relu (w ⬝ᵥ xhat (xs i)))) ^ 2 ∂σS) :
    Coercive (gram KNTK xs) lam := by
  intro c
  set y : Fin n → Fin (p + 1) → ℝ := fun i => augment (xs i)
  set h : (Fin (p + 1) → ℝ) → ℝ := fun u => (∑ i, c i * relu (u ⬝ᵥ y i)) ^ 2
  have hmeas : Measurable h := by
    refine (Finset.measurable_sum _ fun i _ => ?_).pow_const 2
    exact measurable_const.mul (measurable_relu.comp (continuous_id.dotProduct continuous_const).measurable)
  have hhom : ∀ r : ℝ, 0 < r → ∀ u, h (r • u) = r ^ 2 * h u := by
    intro r hr u
    simp only [h, smul_dotProduct, smul_eq_mul, relu_smul_pos hr.le]
    rw [← mul_pow]; congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  have hpol := hpolar h hmeas hhom (fun u => sq_nonneg _)
  -- rewrite through `x̃_i = ‖x̃_i‖ x̂_i`
  set d : Fin n → ℝ := fun i => vnorm (y i)
  have hd1 : ∀ i, 1 ≤ d i := fun i => one_le_vnorm_augment (xs i)
  have hdy : ∀ i (w : Fin (p + 1) → ℝ), relu (w ⬝ᵥ y i) = d i * relu (w ⬝ᵥ xhat (xs i)) := by
    intro i w
    have hd0 : 0 < d i := lt_of_lt_of_le one_pos (hd1 i)
    have : y i = d i • xhat (xs i) := by
      simp only [xhat, smul_smul, d, y]
      rw [mul_inv_cancel₀ hd0.ne', one_smul]
    rw [this, dotProduct_smul, smul_eq_mul, relu_smul_pos hd0.le]
  have hsphere : (p + 1 : ℝ) * ∫ w, h w ∂σS
      = ∫ w, (∑ i, (c i * d i) * (sqrt (p + 1) * relu (w ⬝ᵥ xhat (xs i)))) ^ 2 ∂σS := by
    rw [← integral_const_mul]
    congr 1; funext w
    simp only [h, hdy]
    have hs : sqrt ((p : ℝ) + 1) ^ 2 = p + 1 := sq_sqrt (by positivity)
    have e : ∑ i, c i * d i * (sqrt ((p : ℝ) + 1) * relu (w ⬝ᵥ xhat (xs i)))
        = sqrt ((p : ℝ) + 1) * ∑ i, c i * (d i * relu (w ⬝ᵥ xhat (xs i))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [e, mul_pow, hs]
  have hE := hE6 (fun i => c i * d i)
  have hcd : nsq c ≤ nsq (fun i => c i * d i) := by
    rw [nsq_eq_sum, nsq_eq_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_pow]
    have : 1 ≤ d i ^ 2 := one_le_pow₀ (hd1 i)
    nlinarith [sq_nonneg (c i)]
  calc lam * nsq c ≤ lam * nsq (fun i => c i * d i) := mul_le_mul_of_nonneg_left hcd hlam
    _ ≤ _ := hE
    _ = ∫ u, h u ∂stdGauss p := by rw [hpol, hsphere]
    _ ≤ c ⬝ᵥ (gram KNTK xs *ᵥ c) := gram_quad_ge xs c

/-- If a symmetric matrix is `λ`-coercive then `λ ≤ λ_min`. -/
theorem le_lamMin_of_coercive {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsHermitian)
    (hn : 0 < n) {lam : ℝ} (hc : Coercive K lam) : lam ≤ lamMin hK hn := by
  apply Finset.le_inf'
  intro i _
  set e : Fin n → ℝ := ⇑(hK.eigenvectorBasis i)
  have hnorm : nsq e = 1 := by
    have := hK.eigenvectorBasis.orthonormal.1 i
    have h2 : ‖hK.eigenvectorBasis i‖ ^ 2 = 1 := by rw [this]; norm_num
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at h2
    simpa [nsq, dotProduct_comm] using h2
  have hev : hK.eigenvalues i = e ⬝ᵥ (K *ᵥ e) := by
    rw [hK.eigenvalues_eq i]; simp [e]
  have := hc e
  rw [hnorm, mul_one] at this
  rw [hev]; exact this

/-! ## Lemma E.8 -/

/-- The last coordinate of `x̂ = ϕ(x)` is `(‖x‖² + 1)^{-1/2} ≥ (A² + 1)^{-1/2}`: all normalized
points lie in the open upper hemisphere, bounded away from the equator. -/
theorem xhat_last {p : ℕ} (x : Fin p → ℝ) {A : ℝ} (hx : nsq x ≤ A ^ 2) :
    xhat x (Fin.last p) = (sqrt (nsq x + 1))⁻¹ ∧ (sqrt (A ^ 2 + 1))⁻¹ ≤ xhat x (Fin.last p) := by
  have h1 : xhat x (Fin.last p) = (sqrt (nsq x + 1))⁻¹ := by
    have hv : vnorm (augment x) = sqrt (nsq x + 1) := by rw [vnorm, nsq_augment]
    simp only [xhat, Pi.smul_apply, smul_eq_mul, hv]
    simp [augment, Fin.snoc_last]
  refine ⟨h1, ?_⟩
  rw [h1]
  apply inv_anti₀ (sqrt_pos.2 (by linarith [nsq_nonneg x]))
  exact sqrt_le_sqrt (by linarith)

/-- `|v_k| ≤ ‖v‖`. -/
theorem abs_coord_le_vnorm {k : ℕ} (v : Fin k → ℝ) (j : Fin k) : |v j| ≤ vnorm v := by
  rw [vnorm, ← sqrt_sq_eq_abs]
  apply sqrt_le_sqrt
  rw [nsq_eq_sum]
  exact Finset.single_le_sum (f := fun i => v i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)

/-- **Lemma E.8, antipodal step**: `‖x̂_i + x̂_k‖ ≥ 2/√(A²+1)`, so for `ε ≤ 2/√(A²+1)` the event
`‖x̂_i + x̂_k‖ < ε` is empty and only `‖x̂_i - x̂_k‖ < ε` matters. -/
theorem lemma_E8_antipodal {p : ℕ} {x x' : Fin p → ℝ} {A : ℝ} (hx : nsq x ≤ A ^ 2)
    (hx' : nsq x' ≤ A ^ 2) : 2 / sqrt (A ^ 2 + 1) ≤ vnorm (xhat x + xhat x') := by
  have h1 := (xhat_last x hx).2
  have h2 := (xhat_last x' hx').2
  have h3 := abs_coord_le_vnorm (xhat x + xhat x') (Fin.last p)
  simp only [Pi.add_apply] at h3
  have : 2 / sqrt (A ^ 2 + 1) = (sqrt (A ^ 2 + 1))⁻¹ + (sqrt (A ^ 2 + 1))⁻¹ := by ring
  rw [this]
  linarith [le_abs_self (xhat x (Fin.last p) + xhat x' (Fin.last p))]

/-- **Lemma E.8, Jacobian of the normalization map**: with `s = ‖x‖² + 1`, the Gram matrix of the
Jacobian `Dϕ(x) = s^{-3/2} [s I - x xᵀ ; -xᵀ]` is `(1/s)(I - x xᵀ/s)`, whose determinant is
`s^{-(p+1)}`; hence `J_ϕ(x) = (‖x‖² + 1)^{-(p+1)/2}`. Here we prove the algebraic identity
`det(I - x xᵀ/s) = 1/s` (matrix determinant lemma). -/
theorem lemma_E8_det {p : ℕ} (x : Fin p → ℝ) :
    det (1 - (nsq x + 1)⁻¹ • (replicateCol (Fin 1) x * replicateRow (Fin 1) x))
      = (nsq x + 1)⁻¹ := by
  have hs : 0 < nsq x + 1 := by linarith [nsq_nonneg x]
  have e : 1 - (nsq x + 1)⁻¹ • (replicateCol (Fin 1) x * replicateRow (Fin 1) x)
      = 1 + replicateCol (Fin 1) (-(nsq x + 1)⁻¹ • x) * replicateRow (Fin 1) x := by
    rw [sub_eq_add_neg, ← neg_smul, ← Matrix.smul_mul]
    congr 2
  rw [e, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul]
  have : x ⬝ᵥ x = nsq x := rfl
  rw [this]; field_simp; ring

/-- **Lemma E.8, density bound**: with `s = ‖x‖² + 1 ≤ A² + 1` and `f_μ ≤ M_μ`, the density
`f_ν(z) = f_μ(ϕ⁻¹(z)) · s^{(p+1)/2}` of `ν = ϕ_# μ` w.r.t. the surface measure is at most
`M_μ (A² + 1)^{(p+1)/2}`. (The change of variables itself — the area formula [36, Thm 3.9] — is
an imported result.) -/
theorem lemma_E8_density {p : ℕ} {fμ Mμ s A : ℝ} (hf0 : 0 ≤ fμ) (hf : fμ ≤ Mμ) (hs0 : 1 ≤ s)
    (hs : s ≤ A ^ 2 + 1) : fμ * s ^ (((p : ℝ) + 1) / 2) ≤ Mμ * (A ^ 2 + 1) ^ (((p : ℝ) + 1) / 2) := by
  have hM : 0 ≤ Mμ := le_trans hf0 hf
  exact mul_le_mul hf (rpow_le_rpow (by linarith) hs (by positivity)) (by positivity) hM

/-- **Lemma E.8, union bound and choice of `ε`**: if each pair satisfies
`P(‖x̂_i - x̂_k‖ < ε) ≤ c ε^p` (density bound + Lemma I.4, with
`c = M_μ (A²+1)^{(p+1)/2} v_p (π/2)^p`), then
`P(∃ i < k, ‖x̂_i - x̂_k‖ < ε) ≤ c ε^p n²/2`, which is `≤ δ` as soon as
`ε ≤ (2δ/(c n²))^{1/p}`. -/
theorem lemma_E8_union {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {D : Fin n → Fin n → Set Ω} {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε) {p : ℕ}
    (hpair : ∀ i k, i < k → P.real (D i k) ≤ c * ε ^ p) :
    P.real (⋃ i, ⋃ k, ⋃ (_ : i < k), D i k) ≤ c * ε ^ p * ((n : ℝ) ^ 2 / 2) := by
  have hcount : ((Finset.univ.filter fun ik : Fin n × Fin n => ik.1 < ik.2).card : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have h1 : (Finset.univ.filter fun ik : Fin n × Fin n => ik.1 < ik.2).card * 2 ≤ n * n := by
      have hsym : (Finset.univ.filter fun ik : Fin n × Fin n => ik.1 < ik.2).card
          = (Finset.univ.filter fun ik : Fin n × Fin n => ik.2 < ik.1).card := by
        apply Finset.card_bij (fun ik _ => (ik.2, ik.1))
        · intro a ha; simpa using ha
        · intro a _ b _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
        · intro b hb; exact ⟨(b.2, b.1), by simpa using hb, rfl⟩
      have hdisj : Disjoint (Finset.univ.filter fun ik : Fin n × Fin n => ik.1 < ik.2)
          (Finset.univ.filter fun ik : Fin n × Fin n => ik.2 < ik.1) := by
        rw [Finset.disjoint_filter]; intro a _ h1 h2; exact absurd (h1.trans h2) (lt_irrefl _)
      have := Finset.card_union_of_disjoint hdisj
      have hle : (Finset.univ.filter fun ik : Fin n × Fin n => ik.1 < ik.2) ∪
          (Finset.univ.filter fun ik : Fin n × Fin n => ik.2 < ik.1) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.card_le_card hle
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
      omega
    have : ((Finset.univ.filter fun ik : Fin n × Fin n => ik.1 < ik.2).card : ℝ) * 2 ≤ n * n := by
      exact_mod_cast h1
    nlinarith
  have hU : (⋃ i, ⋃ k, ⋃ (_ : i < k), D i k)
      = ⋃ ik ∈ (Finset.univ.filter fun ik : Fin n × Fin n => ik.1 < ik.2), D ik.1 ik.2 := by
    ext ω; simp
  rw [hU]
  calc P.real (⋃ ik ∈ (Finset.univ.filter fun ik : Fin n × Fin n => ik.1 < ik.2), D ik.1 ik.2)
      ≤ ∑ ik ∈ (Finset.univ.filter fun ik : Fin n × Fin n => ik.1 < ik.2), P.real (D ik.1 ik.2) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ik ∈ (Finset.univ.filter fun ik : Fin n × Fin n => ik.1 < ik.2), c * ε ^ p :=
        Finset.sum_le_sum fun ik hik => hpair _ _ (by simpa using hik)
    _ = c * ε ^ p * (Finset.univ.filter fun ik : Fin n × Fin n => ik.1 < ik.2).card := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ c * ε ^ p * ((n : ℝ) ^ 2 / 2) := by gcongr

/-- **Lemma E.8, choice of `ε`**: `c ε^p n²/2 ≤ δ` whenever `0 ≤ ε ≤ (2δ/(c n²))^{1/p}`. -/
theorem lemma_E8_eps {c ε δ n : ℝ} {p : ℕ} (hp : 0 < p) (hc : 0 < c) (hn : 0 < n) (hδ : 0 < δ)
    (hε : 0 ≤ ε) (hεle : ε ≤ (2 * δ / (c * n ^ 2)) ^ (1 / (p : ℝ))) :
    c * ε ^ p * (n ^ 2 / 2) ≤ δ := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : ε ^ p ≤ 2 * δ / (c * n ^ 2) := by
    have := pow_le_pow_left₀ hε hεle p
    rwa [← rpow_natCast ((2 * δ / (c * n ^ 2)) ^ (1 / (p : ℝ))) p, ← rpow_mul (by positivity),
      one_div_mul_cancel hpr.ne', rpow_one] at this
  have h2 : c * ε ^ p * (n ^ 2 / 2) ≤ c * (2 * δ / (c * n ^ 2)) * (n ^ 2 / 2) := by gcongr
  calc _ ≤ c * (2 * δ / (c * n ^ 2)) * (n ^ 2 / 2) := h2
    _ = δ := by field_simp

/-! ## Lemma E.9 and Corollary E.10 -/

/-- `ε`-separation (Definition E.5). -/
def EpsSeparated {k n : ℕ} (z : Fin n → Fin k → ℝ) (ε : ℝ) : Prop :=
  ∀ i j, i ≠ j → ε ≤ vnorm (z i - z j) ∧ ε ≤ vnorm (z i + z j)

theorem EpsSeparated.mono {k n : ℕ} {z : Fin n → Fin k → ℝ} {ε ε' : ℝ} (h : EpsSeparated z ε)
    (hε : ε' ≤ ε) : EpsSeparated z ε' := fun i j hij =>
  ⟨hε.trans (h i j hij).1, hε.trans (h i j hij).2⟩

/-- **Lemma E.9**: on the event of Lemma E.8 (the normalized data are `ε̄`-separated), for every
`0 < ε ≤ min(1, ε̄)`, `λ₀ ≥ C(1 + g(ε))⁻³ε⁴` — provided Lemma E.6 of [55] holds for every
`ε ∈ (0, 1]` and every `ε`-separated normalized dataset (hypothesis `hE6`). -/
theorem lemma_E9 {p n : ℕ} (hn : 0 < n) (xs : Fin n → Fin p → ℝ) {σS : Measure (Fin (p + 1) → ℝ)}
    (hpolar : GaussianPolar p σS) (h : ℝ → ℝ) (hh : ∀ ε, 0 < ε → ε ≤ 1 → 0 ≤ h ε)
    (hE6 : ∀ ε, 0 < ε → ε ≤ 1 → EpsSeparated (fun i => xhat (xs i)) ε → ∀ c : Fin n → ℝ,
      h ε * nsq c ≤ ∫ w, (∑ i, c i * (sqrt (p + 1) * relu (w ⬝ᵥ xhat (xs i)))) ^ 2 ∂σS)
    {εbar : ℝ} (hsep : EpsSeparated (fun i => xhat (xs i)) εbar) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hεbar : ε ≤ εbar) :
    h ε ≤ lamMin (gram_isHermitian (Kf := KNTK) (xs := xs) KNTK_symm) hn :=
  le_lamMin_of_coercive _ hn (lemma_E7 xs hpolar (hh ε hε0 hε1)
    (hE6 ε hε0 hε1 (hsep.mono hεbar)))

/-- `g(ε) = (p+1) ln(1/ε) / ln(p+1)` (Lemma E.6). -/
def gE (p : ℕ) (ε : ℝ) : ℝ := ((p : ℝ) + 1) * log (1 / ε) / log ((p : ℝ) + 1)

/-- `h(ε) = C (1 + g(ε))⁻³ ε⁴` (Lemma E.7). -/
def hE (C : ℝ) (p : ℕ) (ε : ℝ) : ℝ := C * ((1 + gE p ε)⁻¹) ^ 3 * ε ^ 4

/-- `ε₀(n, δ) = (2/π)(2δ/(M n²))^{1/p}` (Lemma E.8). -/
def eps0 (M : ℝ) (p : ℕ) (n δ : ℝ) : ℝ := 2 / π * (2 * δ / (M * n ^ 2)) ^ (1 / (p : ℝ))

set_option maxHeartbeats 1000000 in
/-- **Corollary E.10** (the algebra): with `λ⋆ = h(min(ε_A, ε₀(n,δ)))` there is a constant `C'`
depending only on `C, p, M, ε_A` such that
`λ⋆⁻¹ ≤ C' n^{8/p} δ^{-4/p} (ln n + ln(1/δ))³` for all `n ≥ 3` and `δ ∈ (0,1)`. Combined with
Lemma E.9 (which gives `λ₀ ≥ λ⋆` with probability `≥ 1 - δ`), this is Corollary E.10. -/
theorem corollary_E10 {C M εA : ℝ} {p : ℕ} (hp : 1 ≤ p) (hC : 0 < C) (hM : 0 < M)
    (hεA0 : 0 < εA) (hεA1 : εA ≤ 1) :
    ∃ C' > 0, ∀ n δ : ℝ, 3 ≤ n → 0 < δ → δ < 1 →
      (hE C p (min εA (eps0 M p n δ)))⁻¹
        ≤ C' * n ^ (8 / (p : ℝ)) * δ ^ (-(4 / (p : ℝ))) * (log n + log (1 / δ)) ^ 3 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  set q : ℝ := 1 / (p : ℝ) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := by rw [hq, div_le_one (by linarith)]; exact hp1
  set LA := log (1 / εA)
  have hLA : 0 ≤ LA := log_nonneg (one_le_one_div hεA0 hεA1)
  have hlp : 0 < log ((p : ℝ) + 1) := log_pos (by linarith)
  set a := ((p : ℝ) + 1) / log ((p : ℝ) + 1)
  have ha : 0 < a := by positivity
  set K2 := LA + |log (π / 2)| + |log (M / 2)| + 2
  set K1 := 1 + a * K2
  have hK2 : 0 ≤ K2 := by positivity
  have hK1 : 0 < K1 := by positivity
  set K0 := (π / 2) ^ 4 * (M / 2) ^ (4 / (p : ℝ))
  have hK0 : 0 ≤ K0 := by positivity
  refine ⟨C⁻¹ * K1 ^ 3 * ((εA⁻¹) ^ 4 + K0), by positivity, ?_⟩
  intro n δ hn hδ0 hδ1
  have hn0 : 0 < n := by linarith
  set X := 2 * δ / (M * n ^ 2) with hXdef
  have hX : 0 < X := by positivity
  set e0 := eps0 M p n δ with he0def
  have he0 : e0 = 2 / π * X ^ q := rfl
  have he0p : 0 < e0 := by rw [he0]; positivity
  set ε := min εA e0
  have hε0 : 0 < ε := lt_min hεA0 he0p
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans hεA1
  have hlogn : 1 ≤ log n := by
    rw [le_log_iff_exp_le hn0]; exact exp_one_le_three.trans hn
  have hlogδ : 0 ≤ log (1 / δ) := log_nonneg (one_le_one_div hδ0 hδ1.le)
  set L := log n + log (1 / δ)
  have hL1 : 1 ≤ L := by linarith
  set N := n ^ (8 / (p : ℝ)) * δ ^ (-(4 / (p : ℝ)))
  have hN1 : 1 ≤ N := by
    have h1 : 1 ≤ n ^ (8 / (p : ℝ)) := one_le_rpow (by linarith) (by positivity)
    have h4 : 0 ≤ 4 / (p : ℝ) := by positivity
    have h2 : 1 ≤ δ ^ (-(4 / (p : ℝ))) :=
      one_le_rpow_of_pos_of_le_one_of_nonpos hδ0 hδ1.le (by linarith)
    simp only [N]; nlinarith
  -- `ε₀⁻⁴ = K₀ n^{8/p} δ^{-4/p}`
  have hXinv : X⁻¹ = (M / 2 * n ^ 2) * δ⁻¹ := by
    rw [hXdef]; field_simp
  have hkey : ((X ^ q)⁻¹) ^ 4 = (M / 2) ^ (4 / (p : ℝ)) * N := by
    rw [← inv_rpow hX.le, ← rpow_natCast, ← rpow_mul (inv_nonneg.2 hX.le), hXinv,
      mul_rpow (by positivity) (inv_nonneg.2 hδ0.le), mul_rpow (by positivity) (by positivity),
      inv_rpow hδ0.le, ← rpow_neg hδ0.le, ← rpow_natCast n 2, ← rpow_mul hn0.le]
    have e1 : q * ((4 : ℕ) : ℝ) = 4 / (p : ℝ) := by rw [hq]; push_cast; ring
    have e2 : ((2 : ℕ) : ℝ) * (4 / (p : ℝ)) = 8 / (p : ℝ) := by push_cast; ring
    rw [e1, e2]; ring
  have he0inv : (e0⁻¹) ^ 4 = K0 * N := by
    rw [he0, mul_inv, inv_div, mul_pow, hkey]; ring
  have hεinv : (ε⁻¹) ^ 4 ≤ (εA⁻¹) ^ 4 + K0 * N := by
    rcases le_total εA e0 with h | h
    · rw [show ε = εA from min_eq_left h]
      have : 0 ≤ K0 * N := by positivity
      linarith
    · rw [show ε = e0 from min_eq_right h, he0inv]
      have : 0 ≤ (εA⁻¹) ^ 4 := by positivity
      linarith
  -- `0 ≤ ln(1/ε) ≤ K₂ L`
  have hlε0 : 0 ≤ log (1 / ε) := log_nonneg (one_le_one_div hε0 hε1)
  have hlε : log (1 / ε) ≤ K2 * L := by
    have hb1 : |log (π / 2)| ≤ |log (π / 2)| * L := le_mul_of_one_le_right (abs_nonneg _) hL1
    have hb2 : |log (M / 2)| ≤ |log (M / 2)| * L := le_mul_of_one_le_right (abs_nonneg _) hL1
    have hb3 : LA ≤ LA * L := le_mul_of_one_le_right hLA hL1
    have hK2L : K2 * L = LA * L + |log (π / 2)| * L + |log (M / 2)| * L + 2 * L := by ring
    rcases le_total εA e0 with h | h
    · rw [show ε = εA from min_eq_left h, hK2L]
      have : 0 ≤ |log (π / 2)| * L := by positivity
      have : 0 ≤ |log (M / 2)| * L := by positivity
      linarith
    · rw [show ε = e0 from min_eq_right h, hK2L]
      have hXl : log X = log 2 + log δ - log M - 2 * log n := by
        have h2δ : (2 : ℝ) * δ ≠ 0 := by positivity
        have hMn : M * n ^ 2 ≠ 0 := by positivity
        rw [hXdef, log_div h2δ hMn, log_mul (by norm_num) hδ0.ne', log_mul hM.ne' (by positivity),
          log_pow]
        push_cast; ring
      have h2π : (2 : ℝ) / π ≠ 0 := by positivity
      have hXq : X ^ q ≠ 0 := (rpow_pos_of_pos hX q).ne'
      have h1 : log (1 / e0) = -(log 2 - log π) - q * (log 2 + log δ - log M - 2 * log n) := by
        rw [one_div, log_inv, he0, log_mul h2π hXq, log_rpow hX,
          log_div (by norm_num) pi_pos.ne', hXl]
        ring
      have hπ : log (π / 2) = log π - log 2 := log_div pi_pos.ne' (by norm_num)
      have hM2 : log (M / 2) = log M - log 2 := log_div hM.ne' (by norm_num)
      have hδl : log (1 / δ) = -log δ := by rw [one_div, log_inv]
      have c1 : q * (log M - log 2) ≤ |log (M / 2)| := by
        rw [← hM2]
        calc q * log (M / 2) ≤ q * |log (M / 2)| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hq0.le
          _ ≤ |log (M / 2)| := mul_le_of_le_one_left (abs_nonneg _) hq1
      have c2 : q * (-log δ) ≤ -log δ := by
        rw [← hδl]; exact mul_le_of_le_one_left hlogδ hq1
      have c3 : q * log n ≤ log n := mul_le_of_le_one_left (by linarith) hq1
      have c4 : log π - log 2 ≤ |log (π / 2)| := by rw [← hπ]; exact le_abs_self _
      have : 0 ≤ LA * L := by positivity
      have hLe : L = log n - log δ := by simp only [L, hδl]; ring
      rw [h1]
      linarith
  -- `1 ≤ 1 + g(ε) ≤ K₁ L`
  have hg : gE p ε = a * log (1 / ε) := by simp only [gE, a]; ring
  have hg1 : 1 ≤ 1 + gE p ε := by rw [hg]; nlinarith
  have hgK : 1 + gE p ε ≤ K1 * L := by
    rw [hg]
    have : a * log (1 / ε) ≤ a * (K2 * L) := mul_le_mul_of_nonneg_left hlε ha.le
    have hKL : K1 * L = L + a * (K2 * L) := by simp only [K1]; ring
    rw [hKL]; linarith
  have hinv : (hE C p ε)⁻¹ = C⁻¹ * (1 + gE p ε) ^ 3 * (ε⁻¹) ^ 4 := by
    simp only [hE]
    rw [mul_inv, mul_inv, inv_pow, inv_inv, inv_pow]
  rw [hinv]
  have hA : (εA⁻¹) ^ 4 ≤ (εA⁻¹) ^ 4 * N := le_mul_of_one_le_right (by positivity) hN1
  calc C⁻¹ * (1 + gE p ε) ^ 3 * (ε⁻¹) ^ 4
      ≤ C⁻¹ * (K1 * L) ^ 3 * ((εA⁻¹) ^ 4 + K0 * N) := by
        gcongr
    _ ≤ C⁻¹ * (K1 * L) ^ 3 * (((εA⁻¹) ^ 4 + K0) * N) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [add_mul]; linarith
    _ = C⁻¹ * K1 ^ 3 * ((εA⁻¹) ^ 4 + K0) * n ^ (8 / (p : ℝ)) * δ ^ (-(4 / (p : ℝ))) * L ^ 3 := by
        simp only [N]; ring

end BilevelNTK
