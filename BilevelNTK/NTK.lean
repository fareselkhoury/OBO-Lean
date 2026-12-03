/-
# Lemmas D.1, D.2, E.13, E.15 and I.5: the infinite-width NTK gradient flow

`K` is the symmetric NTK Gram matrix on the `n` training inputs, `A = K/n` and `λ₀` its smallest
eigenvalue (`lamMin`). Vectors are `Fin n → ℝ` and `nsq v = v ⬝ᵥ v` is the squared Euclidean norm.
The matrix exponential `e^{-tA}` is defined by spectral calculus (`expNeg`). Here the kernel
bound `|K| ≤ κ` is a hypothesis; for `K^NTK` it is Lemma E.2 (`lemma_E2` in `Network.lean`).

* `rayleigh_lamMin`: `λ₀ ‖v‖² ≤ vᵀ K v`.
* `Coercive`, `coercive_div_of_lamMin`: coercive matrices.
* `IsNTKFlow`: the NTK gradient flow and its residual equation.

Main results
* `lemma_I5`: Lemma I.5, `‖e^{-tK/n} v‖ ≤ e^{-λ₀t/n} ‖v‖`.
* `lemma_D1`: Lemma D.1 (linear representation `h^NTK_{t,ω} = Φ_t Y_ω`).
* `lemma_D2`: Lemma D.2, `|Φ_t c (x)| ≤ κ √n ‖c‖ / λ₀`.
* `lemma_E13_NTK`: Lemma E.13 (NTK part), `‖r^NTK(t)‖ ≤ e^{-λ₀t/n} √n B`.
* `lemma_E15`: Lemma E.15, `|f^NTK_t(x)| ≤ κ B t`.
-/
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

open scoped Matrix RealInnerProductSpace
open Matrix Set Filter

noncomputable section

namespace BilevelNTK

variable {n : ℕ}

/-- Squared Euclidean norm of a vector. -/
def nsq (v : Fin n → ℝ) : ℝ := v ⬝ᵥ v

theorem nsq_nonneg (v : Fin n → ℝ) : 0 ≤ nsq v := by
  unfold nsq dotProduct; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem nsq_eq_sum (v : Fin n → ℝ) : nsq v = ∑ i, v i ^ 2 := by
  unfold nsq dotProduct; congr 1; funext i; ring

theorem eq_zero_of_nsq_le_zero {v : Fin n → ℝ} (h : nsq v ≤ 0) : v = 0 :=
  dotProduct_self_eq_zero.1 (le_antisymm h (nsq_nonneg v))

/-- Cauchy–Schwarz for the dot product, squared form. -/
theorem dot_sq_le (v w : Fin n → ℝ) : (v ⬝ᵥ w) ^ 2 ≤ nsq v * nsq w := by
  unfold dotProduct
  rw [nsq_eq_sum, nsq_eq_sum]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem dot_le (v w : Fin n → ℝ) : v ⬝ᵥ w ≤ Real.sqrt (nsq v) * Real.sqrt (nsq w) := by
  rw [← Real.sqrt_mul (nsq_nonneg v)]
  exact Real.le_sqrt_of_sq_le (dot_sq_le v w)

/-- `A` is `μ`-coercive: `μ ‖v‖² ≤ vᵀ A v` for every `v`. -/
def Coercive (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) : Prop := ∀ v, μ * nsq v ≤ v ⬝ᵥ (A *ᵥ v)

/-! ### The smallest eigenvalue and the Rayleigh bound -/

/-- The smallest eigenvalue `λ₀` of a symmetric matrix (`n ≥ 1`). -/
def lamMin {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsHermitian) (hn : 0 < n) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ hK.eigenvalues

theorem lamMin_le {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsHermitian) (hn : 0 < n) (i : Fin n) :
    lamMin hK hn ≤ hK.eigenvalues i := Finset.inf'_le _ (Finset.mem_univ i)

/-- **Rayleigh bound**: `λ₀ ‖v‖² ≤ vᵀ K v`, i.e. `K` is `λ₀`-coercive. -/
theorem rayleigh_lamMin {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsHermitian) (hn : 0 < n) :
    Coercive K (lamMin hK hn) := by
  intro v
  set b := hK.eigenvectorBasis
  set v' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  set c : Fin n → ℝ := fun i => ⟪b i, v'⟫
  have hv : v = ∑ i, c i • ⇑(b i) := by
    have h := b.sum_repr' v'
    have h2 := congrArg (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) h
    rw [map_sum] at h2
    simp only [map_smul] at h2
    exact h2.symm
  have hKv : K *ᵥ v = ∑ i, (c i * hK.eigenvalues i) • ⇑(b i) := by
    rw [hv, Matrix.mulVec_sum]
    congr 1; funext i
    rw [Matrix.mulVec_smul, hK.mulVec_eigenvectorBasis, smul_smul]
  -- orthonormality in dot-product form
  have hdot : ∀ i j, (⇑(b i) : Fin n → ℝ) ⬝ᵥ ⇑(b j) = if i = j then 1 else 0 := by
    intro i j
    have := b.orthonormal
    rw [orthonormal_iff_ite] at this
    have h := this i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [dotProduct_comm] using h
  have hnsq : nsq v = ∑ i, c i ^ 2 := by
    unfold nsq
    rw [hv, sum_dotProduct]
    simp_rw [dotProduct_sum, smul_dotProduct, dotProduct_smul, hdot]
    simp [sq]
  have hquad : v ⬝ᵥ (K *ᵥ v) = ∑ i, hK.eigenvalues i * c i ^ 2 := by
    rw [hKv, hv, sum_dotProduct]
    simp_rw [dotProduct_sum, smul_dotProduct, dotProduct_smul, hdot]
    simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    congr 1; funext i; ring
  rw [hnsq, hquad, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    have := lamMin_le hK hn i
    nlinarith [sq_nonneg (c i)]

theorem Coercive.smul {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} (h : Coercive A μ) {a : ℝ}
    (ha : 0 ≤ a) : Coercive (a • A) (a * μ) := by
  intro v
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h v) ha

/-- On the NTK non-degeneracy event, with `λ₀ = λ_min(K)`, the matrix `A = K/n` is
`λ₀/n`-coercive: this is the form in which `λ₀` enters Lemmas D.1, D.2, E.13 and E.15. -/
theorem coercive_div_of_lamMin {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsHermitian) (hn : 0 < n) :
    Coercive ((1 / (n : ℝ)) • K) (lamMin hK hn / n) := by
  have h := (rayleigh_lamMin hK hn).smul (a := 1 / (n : ℝ)) (by positivity)
  intro v
  have := h v
  rwa [show 1 / (n : ℝ) * lamMin hK hn = lamMin hK hn / n by ring] at this

/-! ### Energy estimate for `r' = -A r` -/

theorem hasDerivAt_nsq {r : ℝ → Fin n → ℝ} {r' : Fin n → ℝ} {t : ℝ} (hr : HasDerivAt r r' t) :
    HasDerivAt (fun s => nsq (r s)) (2 * (r t ⬝ᵥ r')) t := by
  have hri : ∀ i, HasDerivAt (fun s => r s i) (r' i) t := fun i => (hasDerivAt_pi.1 hr) i
  have : HasDerivAt (fun s => ∑ i, r s i ^ 2) (∑ i, 2 * r t i * r' i) t := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa using (hri i).pow 2
  simp_rw [nsq_eq_sum]
  convert this using 1
  unfold dotProduct; rw [Finset.mul_sum]; congr 1; funext i; ring

/-- **Energy estimate.** If `r' = -A r` on `ℝ` and `A` is `μ`-coercive, then
`‖r(t)‖² ≤ e^{-2μt} ‖r(0)‖²` for `t ≥ 0`. -/
theorem nsq_le_of_hasDerivAt {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} (hA : Coercive A μ)
    {r : ℝ → Fin n → ℝ} (hr : ∀ t, HasDerivAt r (-(A *ᵥ r t)) t) {t : ℝ} (ht : 0 ≤ t) :
    nsq (r t) ≤ Real.exp (-(2 * μ * t)) * nsq (r 0) := by
  set φ : ℝ → ℝ := fun s => Real.exp (2 * μ * s) * nsq (r s)
  have hφ : ∀ s, HasDerivAt φ (Real.exp (2 * μ * s) * (2 * μ) * nsq (r s)
      + Real.exp (2 * μ * s) * (2 * (r s ⬝ᵥ -(A *ᵥ r s)))) s := by
    intro s
    have h1 : HasDerivAt (fun s => Real.exp (2 * μ * s)) (Real.exp (2 * μ * s) * (2 * μ)) s := by
      have := ((hasDerivAt_id s).const_mul (2 * μ)).exp
      simpa using this
    exact h1.mul (hasDerivAt_nsq (hr s))
  have hanti : Antitone φ := by
    apply antitone_of_hasDerivAt_nonpos hφ
    intro s
    have := hA (r s)
    have he := Real.exp_pos (2 * μ * s)
    simp only [Pi.zero_apply, dotProduct_neg]
    nlinarith
  have := hanti ht
  simp only [φ, mul_zero, Real.exp_zero, one_mul] at this
  rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact this

/-- Two solutions of `r' = -A r` with the same initial value agree on `[0, ∞)`. -/
theorem ode_unique {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} (hA : Coercive A μ)
    {r s : ℝ → Fin n → ℝ} (hr : ∀ t, HasDerivAt r (-(A *ᵥ r t)) t)
    (hs : ∀ t, HasDerivAt s (-(A *ᵥ s t)) t) (h0 : r 0 = s 0) {t : ℝ} (ht : 0 ≤ t) :
    r t = s t := by
  have hd : ∀ t, HasDerivAt (fun u => r u - s u) (-(A *ᵥ (r t - s t))) t := by
    intro t
    have := (hr t).sub (hs t)
    simpa [Matrix.mulVec_sub, neg_sub, sub_neg_eq_add, add_comm] using this
  have := nsq_le_of_hasDerivAt hA hd ht
  simp only [h0, sub_self] at this
  have h0' : nsq (0 : Fin n → ℝ) = 0 := by simp [nsq]
  rw [h0', mul_zero] at this
  exact sub_eq_zero.1 (eq_zero_of_nsq_le_zero this)

/-! ### The matrix exponential `e^{-tA}` of a symmetric matrix

For a symmetric `K = U diag(λ) Uᵀ` and `a ∈ ℝ` we define `e^{-t aK} := U diag(e^{-t a λ_i}) Uᵀ`
(spectral calculus; this is the matrix exponential of `-t aK`). We only use the properties
proved below: `E(0) = 1`, `E' = -(aK) E`, symmetry, the semigroup law and `[aK, E(t)] = 0`. -/

variable {K : Matrix (Fin n) (Fin n) ℝ}

/-- `M v` is differentiable whenever `v` is. -/
theorem hasDerivAt_mulVec (M : Matrix (Fin n) (Fin n) ℝ) {w : ℝ → Fin n → ℝ} {w' : Fin n → ℝ}
    {t : ℝ} (hw : HasDerivAt w w' t) : HasDerivAt (fun s => M *ᵥ w s) (M *ᵥ w') t := by
  rw [hasDerivAt_pi]
  intro i
  have hwi : ∀ k, HasDerivAt (fun s => w s k) (w' k) t := fun k => (hasDerivAt_pi.1 hw) k
  have := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => (hwi k).const_mul (M i k))
  simpa [Matrix.mulVec, dotProduct] using this

/-- The eigenvector matrix `U` of a symmetric `K`. -/
def eU (hK : K.IsHermitian) : Matrix (Fin n) (Fin n) ℝ := (hK.eigenvectorUnitary : _)

theorem eU_mul_star (hK : K.IsHermitian) : eU hK * star (eU hK) = 1 :=
  Matrix.mem_unitaryGroup_iff.1 (hK.eigenvectorUnitary).2

theorem star_mul_eU (hK : K.IsHermitian) : star (eU hK) * eU hK = 1 :=
  Matrix.mem_unitaryGroup_iff'.1 (hK.eigenvectorUnitary).2

theorem spectral_smul (hK : K.IsHermitian) (a : ℝ) :
    a • K = eU hK * diagonal (fun i => a * hK.eigenvalues i) * star (eU hK) := by
  conv_lhs => rw [hK.spectral_theorem]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  unfold eU
  congr 2
  ext i j
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, Function.comp_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The semigroup `E(t) = e^{-t a K}` (spectral definition). -/
def expNeg (hK : K.IsHermitian) (a t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  eU hK * diagonal (fun i => Real.exp (-(t * (a * hK.eigenvalues i)))) * star (eU hK)

theorem expNeg_zero (hK : K.IsHermitian) (a : ℝ) : expNeg hK a 0 = 1 := by
  simp [expNeg, eU_mul_star]

theorem expNeg_mulVec (hK : K.IsHermitian) (a t : ℝ) (v : Fin n → ℝ) :
    expNeg hK a t *ᵥ v
      = eU hK *ᵥ fun j => Real.exp (-(t * (a * hK.eigenvalues j))) * (star (eU hK) *ᵥ v) j := by
  unfold expNeg
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  congr 1; funext j; rw [Matrix.mulVec_diagonal]

theorem hasDerivAt_expNeg_mulVec (hK : K.IsHermitian) (a : ℝ) (v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s => expNeg hK a s *ᵥ v) (-((a • K) *ᵥ (expNeg hK a t *ᵥ v))) t := by
  simp_rw [expNeg_mulVec]
  set w := star (eU hK) *ᵥ v
  have hd : HasDerivAt (fun s => fun j => Real.exp (-(s * (a * hK.eigenvalues j))) * w j)
      (fun j => -(a * hK.eigenvalues j) * Real.exp (-(t * (a * hK.eigenvalues j))) * w j) t := by
    rw [hasDerivAt_pi]
    intro j
    have h1 : HasDerivAt (fun s => -(s * (a * hK.eigenvalues j))) (-(a * hK.eigenvalues j)) t := by
      simpa using ((hasDerivAt_id t).mul_const (a * hK.eigenvalues j)).neg
    have := (h1.exp).mul_const (w j)
    convert this using 1; ring
  convert hasDerivAt_mulVec (eU hK) hd using 1
  have hUU : ∀ e : Fin n → ℝ, star (eU hK) *ᵥ (eU hK *ᵥ e) = e := fun e => by
    rw [Matrix.mulVec_mulVec, star_mul_eU, Matrix.one_mulVec]
  rw [spectral_smul hK a, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUU,
    ← Matrix.mulVec_neg]
  congr 1; funext j
  simp only [Pi.neg_apply, Matrix.mulVec_diagonal]
  ring

theorem expNeg_transpose (hK : K.IsHermitian) (a t : ℝ) :
    (expNeg hK a t)ᵀ = expNeg hK a t := by
  unfold expNeg
  have hs : star (eU hK) = (eU hK)ᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hs, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

theorem expNeg_add (hK : K.IsHermitian) (a s t : ℝ) :
    expNeg hK a (s + t) = expNeg hK a s * expNeg hK a t := by
  unfold expNeg
  have : eU hK * diagonal (fun i => Real.exp (-(s * (a * hK.eigenvalues i)))) * star (eU hK) *
      (eU hK * diagonal (fun i => Real.exp (-(t * (a * hK.eigenvalues i)))) * star (eU hK))
      = eU hK * (diagonal (fun i => Real.exp (-(s * (a * hK.eigenvalues i)))) *
        (star (eU hK) * eU hK) * diagonal (fun i => Real.exp (-(t * (a * hK.eigenvalues i)))))
        * star (eU hK) := by simp only [Matrix.mul_assoc]
  rw [this, star_mul_eU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  congr 2; ext i j; simp only [diagonal_apply]; split_ifs
  · rw [← Real.exp_add]; congr 1; ring
  · rfl

theorem commute_expNeg (hK : K.IsHermitian) (a t : ℝ) : Commute (a • K) (expNeg hK a t) := by
  unfold Commute SemiconjBy
  rw [spectral_smul hK a, expNeg]
  have e1 : ∀ D₁ D₂ : Matrix (Fin n) (Fin n) ℝ, eU hK * D₁ * star (eU hK) *
      (eU hK * D₂ * star (eU hK)) = eU hK * (D₁ * D₂) * star (eU hK) := by
    intro D₁ D₂
    calc _ = eU hK * D₁ * (star (eU hK) * eU hK) * D₂ * star (eU hK) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [star_mul_eU, Matrix.mul_one, Matrix.mul_assoc (eU hK)]
  rw [e1, e1, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 2; congr 1; funext i; ring

/-- **Lemma I.5** (the bound used in the paper): if `aK` is `μ`-coercive then
`‖e^{-taK} v‖² ≤ e^{-2μt} ‖v‖²` for `t ≥ 0`; with `a = 1/n` and `μ = λ₀/n`, this is
`‖exp(-tK/n)‖_op ≤ exp(-λ₀ t/n)`. -/
theorem lemma_I5 (hK : K.IsHermitian) {a μ : ℝ} (hA : Coercive (a • K) μ) (v : Fin n → ℝ)
    {t : ℝ} (ht : 0 ≤ t) : nsq (expNeg hK a t *ᵥ v) ≤ Real.exp (-(2 * μ * t)) * nsq v := by
  have := nsq_le_of_hasDerivAt hA (r := fun s => expNeg hK a s *ᵥ v)
    (fun s => hasDerivAt_expNeg_mulVec hK a v s) ht
  simpa [expNeg_zero] using this

/-- `‖(1 - e^{-taK}) c‖ ≤ ‖c‖` for `aK` coercive with `μ ≥ 0` and `t ≥ 0`. -/
theorem nsq_one_sub_expNeg_le (hK : K.IsHermitian) {a μ : ℝ} (hμ : 0 ≤ μ)
    (hA : Coercive (a • K) μ) (c : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    nsq ((1 - expNeg hK a t) *ᵥ c) ≤ nsq c := by
  set Eh := expNeg hK a (t / 2)
  have hE : expNeg hK a t = Eh * Eh := by rw [← expNeg_add]; congr 1; ring
  set y := Eh *ᵥ c
  have hcE : c ⬝ᵥ (expNeg hK a t *ᵥ c) = nsq y := by
    rw [hE, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      expNeg_transpose hK]
    unfold nsq; rw [dotProduct_comm]
  have hEE : nsq (expNeg hK a t *ᵥ c) ≤ nsq y := by
    rw [hE, ← Matrix.mulVec_mulVec]
    have := lemma_I5 hK hA y (t := t / 2) (by linarith)
    have h1 : Real.exp (-(2 * μ * (t / 2))) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    nlinarith [nsq_nonneg y]
  have hexp : nsq ((1 - expNeg hK a t) *ᵥ c)
      = nsq c - 2 * (c ⬝ᵥ (expNeg hK a t *ᵥ c)) + nsq (expNeg hK a t *ᵥ c) := by
    unfold nsq
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (expNeg hK a t *ᵥ c) c]
    ring
  rw [hexp, hcE]
  nlinarith [nsq_nonneg y]

theorem isUnit_of_coercive {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hA : Coercive A μ) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have := hA v
  rw [hv, dotProduct_zero] at this
  have : nsq v ≤ 0 := by nlinarith [nsq_nonneg v]
  exact hv0 (eq_zero_of_nsq_le_zero this)

/-- **Lemma D.2, matrix part**: `μ ‖(1 - e^{-tA}) A⁻¹ c‖ ≤ ‖c‖` for `A = aK` `μ`-coercive
(with `μ = λ₀/n` this is `‖M_t‖_op ≤ n/λ₀`). -/
theorem norm_Mt_le (hK : K.IsHermitian) {a μ : ℝ} (hμ : 0 < μ) (hA : Coercive (a • K) μ)
    (c : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ ^ 2 * nsq (((1 - expNeg hK a t) * (a • K)⁻¹) *ᵥ c) ≤ nsq c := by
  set A := a • K
  have hunit := isUnit_of_coercive hμ hA
  have hdet := (Matrix.isUnit_iff_isUnit_det A).1 hunit
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hmul' : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  set w := ((1 - expNeg hK a t) * A⁻¹) *ᵥ c
  have hAw : A *ᵥ w = (1 - expNeg hK a t) *ᵥ c := by
    simp only [w, Matrix.mulVec_mulVec]
    congr 1
    have hc : A * expNeg hK a t = expNeg hK a t * A := (commute_expNeg hK a t).eq
    calc A * ((1 - expNeg hK a t) * A⁻¹) = (A * (1 - expNeg hK a t)) * A⁻¹ :=
          (Matrix.mul_assoc _ _ _).symm
      _ = (A - A * expNeg hK a t) * A⁻¹ := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = (A - expNeg hK a t * A) * A⁻¹ := by rw [hc]
      _ = A * A⁻¹ - expNeg hK a t * (A * A⁻¹) := by rw [Matrix.sub_mul, Matrix.mul_assoc]
      _ = 1 - expNeg hK a t := by rw [hmul, Matrix.mul_one]
  have h1 := hA w
  rw [hAw] at h1
  have h2 := dot_sq_le w ((1 - expNeg hK a t) *ᵥ c)
  have h3 := nsq_one_sub_expNeg_le hK hμ.le hA c ht
  have hw0 := nsq_nonneg w
  have h4 : (μ * nsq w) ^ 2 ≤ nsq w * nsq c := by
    have h5 : (μ * nsq w) ^ 2 ≤ (w ⬝ᵥ ((1 - expNeg hK a t) *ᵥ c)) ^ 2 := by
      have : 0 ≤ μ * nsq w := by positivity
      exact pow_le_pow_left₀ this h1 2
    nlinarith [nsq_nonneg ((1 - expNeg hK a t) *ᵥ c)]
  rcases hw0.eq_or_lt with h | h
  · rw [← h]; simp [nsq_nonneg c]
  · have : μ ^ 2 * nsq w * nsq w ≤ nsq c * nsq w := by nlinarith
    exact le_of_mul_le_mul_right this h

/-! ### Lemma D.1 — linear representation of the NTK predictor -/

section D1

variable {𝒳 : Type*}

/-- The NTK Gram matrix `K = [K^NTK(x_i, x_j)]_{ij}`. -/
def gram (Kf : 𝒳 → 𝒳 → ℝ) (xs : Fin n → 𝒳) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => Kf (xs i) (xs j)

variable {Kf : 𝒳 → 𝒳 → ℝ} {xs : Fin n → 𝒳}

theorem gram_isHermitian (hsym : ∀ x y, Kf x y = Kf y x) : (gram Kf xs).IsHermitian := by
  ext i j
  simp [gram, Matrix.conjTranspose_apply, hsym]

/-- The operator `Φ_t c (x) = (1/n) K(x, X)ᵀ (1 - e^{-tA}) A⁻¹ c`, `A = K/n` (Lemma D.1). -/
def PhiOp (hG : (gram Kf xs).IsHermitian) (t : ℝ) (c : Fin n → ℝ) (x : 𝒳) : ℝ :=
  (1 / (n : ℝ)) * ∑ i, Kf x (xs i) *
    (((1 - expNeg hG (1 / (n : ℝ)) t) * ((1 / (n : ℝ)) • gram Kf xs)⁻¹) *ᵥ c) i

/-- The kernel gradient flow (24): `∂_t f_t(x) = -(1/n) Σ_i K(x, x_i)(f_t(x_i) - Y_i)`,
`f_0 = 0` (mirrored initialization). -/
def IsNTKFlow (Kf : 𝒳 → 𝒳 → ℝ) (xs : Fin n → 𝒳) (Y : Fin n → ℝ) (f : ℝ → 𝒳 → ℝ) : Prop :=
  (∀ x, f 0 x = 0) ∧ ∀ x t, HasDerivAt (fun s => f s x)
    (-(1 / (n : ℝ)) * ∑ i, Kf x (xs i) * (f t (xs i) - Y i)) t

/-- The training residual `r(t) = f_t(X) - Y` of an NTK flow solves `r' = -A r`. -/
theorem residual_hasDerivAt {Y : Fin n → ℝ} {f : ℝ → 𝒳 → ℝ} (hf : IsNTKFlow Kf xs Y f) (t : ℝ) :
    HasDerivAt (fun s => fun i => f s (xs i) - Y i)
      (-(((1 / (n : ℝ)) • gram Kf xs) *ᵥ fun i => f t (xs i) - Y i)) t := by
  rw [hasDerivAt_pi]
  intro j
  have := (hf.2 (xs j) t).sub_const (Y j)
  convert this using 1
  simp only [Matrix.mulVec, dotProduct, gram, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Pi.neg_apply]
  rw [neg_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Lemma D.1** (linear representation of the NTK predictor). On the event `E_{λ₀}` (here: `A =
K/n` is `μ`-coercive with `μ > 0`), every solution of (24) started at `0` satisfies
`f_t = Φ_t Y` for all `t ≥ 0`. -/
theorem lemma_D1 (hG : (gram Kf xs).IsHermitian) {Y : Fin n → ℝ} {f : ℝ → 𝒳 → ℝ}
    (hf : IsNTKFlow Kf xs Y f) {μ : ℝ} (hμ : 0 < μ)
    (hA : Coercive ((1 / (n : ℝ)) • gram Kf xs) μ) {t : ℝ} (ht : 0 ≤ t) (x : 𝒳) :
    f t x = PhiOp hG t Y x := by
  set A := (1 / (n : ℝ)) • gram Kf xs
  set E := expNeg hG (1 / (n : ℝ))
  have hunit := isUnit_of_coercive hμ hA
  have hdet := (Matrix.isUnit_iff_isUnit_det A).1 hunit
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hinv' : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  -- Step 1: the training residual equals `-e^{-tA} Y` on `[0, ∞)`
  have hres : ∀ s, 0 ≤ s → (fun i => f s (xs i) - Y i) = -(E s *ᵥ Y) := by
    intro s hs
    refine ode_unique (s := fun u => -(E u *ᵥ Y)) hA (residual_hasDerivAt hf) (fun u => ?_) ?_ hs
    · have := (hasDerivAt_expNeg_mulVec hG (1 / (n : ℝ)) Y u).neg
      rw [Matrix.mulVec_neg]
      exact this
    · show _ = -(E 0 *ᵥ Y)
      rw [show E 0 = 1 from expNeg_zero hG _, Matrix.one_mulVec]
      funext i; simp [hf.1]
  -- Step 2: integrate the flow at `x`
  set G : ℝ → ℝ := fun s => PhiOp hG s Y x
  have hcomm : ∀ s, (1 - E s) * A⁻¹ = A⁻¹ * (1 - E s) := by
    intro s
    have hc := (commute_expNeg hG (1 / (n : ℝ)) s).eq
    -- `A⁻¹ E = E A⁻¹`
    have : A⁻¹ * E s = E s * A⁻¹ := by
      calc A⁻¹ * E s = A⁻¹ * E s * (A * A⁻¹) := by rw [hinv', mul_one]
        _ = A⁻¹ * (E s * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
        _ = A⁻¹ * (A * E s) * A⁻¹ := by rw [hc]
        _ = E s * A⁻¹ := by rw [← Matrix.mul_assoc, hinv, one_mul]
    rw [sub_mul, mul_sub, one_mul, mul_one, this]
  have hG' : ∀ s, HasDerivAt G ((1 / (n : ℝ)) * ∑ i, Kf x (xs i) * (E s *ᵥ Y) i) s := by
    intro s
    have hv : HasDerivAt (fun u => ((1 - E u) * A⁻¹) *ᵥ Y) (E s *ᵥ Y) s := by
      have h1 : ∀ u, ((1 - E u) * A⁻¹) *ᵥ Y = A⁻¹ *ᵥ Y - A⁻¹ *ᵥ (E u *ᵥ Y) := by
        intro u
        rw [hcomm, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
          Matrix.mulVec_sub]
      simp_rw [h1]
      have h3 := hasDerivAt_mulVec A⁻¹ (hasDerivAt_expNeg_mulVec hG (1 / (n : ℝ)) Y s)
      have h4 := h3.const_sub (A⁻¹ *ᵥ Y)
      convert h4 using 1
      rw [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    have hvi : ∀ i, HasDerivAt (fun u => (((1 - E u) * A⁻¹) *ᵥ Y) i) ((E s *ᵥ Y) i) s :=
      fun i => (hasDerivAt_pi.1 hv) i
    have : HasDerivAt (fun u => ∑ i, Kf x (xs i) * (((1 - E u) * A⁻¹) *ᵥ Y) i)
        (∑ i, Kf x (xs i) * (E s *ᵥ Y) i) s :=
      HasDerivAt.fun_sum fun i _ => (hvi i).const_mul _
    exact this.const_mul _
  have hfx : ∀ s, 0 ≤ s → HasDerivAt (fun u => f u x)
      ((1 / (n : ℝ)) * ∑ i, Kf x (xs i) * (E s *ᵥ Y) i) s := by
    intro s hs
    have := hf.2 x s
    convert this using 1
    have hr := congrFun (hres s hs)
    simp only [Pi.neg_apply] at hr
    simp only [hr, mul_neg, Finset.sum_neg_distrib]
    ring
  have heq := eq_of_has_deriv_right_eq (a := 0) (b := t) (f := fun u => f u x) (g := G)
    (f' := fun s => (1 / (n : ℝ)) * ∑ i, Kf x (xs i) * (E s *ᵥ Y) i)
    (fun s hs => (hfx s hs.1).hasDerivWithinAt) (fun s _ => (hG' s).hasDerivWithinAt)
    (fun s hs => (hfx s hs.1).continuousAt.continuousWithinAt)
    (fun s _ => (hG' s).continuousAt.continuousWithinAt)
    (by simp [G, PhiOp, hf.1, expNeg_zero])
  exact heq t ⟨ht, le_rfl⟩

/-- **Lemma D.2**: with `|K^NTK| ≤ κ` (Lemma E.2) and `A = K/n` being `λ₀/n`-coercive,
`|Φ_t c (x)| ≤ κ √n ‖c‖ / λ₀` for every `x` (hence `‖Φ_t‖_{ℓ²→L²(𝒳)} ≤ κ √n / λ₀`, the
marginal being a probability measure). -/
theorem lemma_D2 (hG : (gram Kf xs).IsHermitian) (hn : 0 < n) {κ : ℝ}
    (hκ : ∀ x y, |Kf x y| ≤ κ) {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hA : Coercive ((1 / (n : ℝ)) • gram Kf xs) (lam0 / n)) (c : Fin n → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (x : 𝒳) :
    |PhiOp hG t c x| ≤ κ * Real.sqrt n / lam0 * Real.sqrt (nsq c) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set w := ((1 - expNeg hG (1 / (n : ℝ)) t) * ((1 / (n : ℝ)) • gram Kf xs)⁻¹) *ᵥ c
  have hμ : 0 < lam0 / n := by positivity
  have hw := norm_Mt_le hG hμ hA c ht
  have hκ0 : 0 ≤ κ := le_trans (abs_nonneg _) (hκ x x)
  set kx : Fin n → ℝ := fun i => Kf x (xs i)
  have hkx : nsq kx ≤ n * κ ^ 2 := by
    rw [nsq_eq_sum]
    calc ∑ i, kx i ^ 2 ≤ ∑ _i : Fin n, κ ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hκ _ _) 2
      _ = n * κ ^ 2 := by simp
  have hdot : |kx ⬝ᵥ w| ≤ Real.sqrt (nsq kx) * Real.sqrt (nsq w) := by
    rw [← Real.sqrt_mul (nsq_nonneg _), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (dot_sq_le kx w)
  have hsw : Real.sqrt (nsq w) ≤ n / lam0 * Real.sqrt (nsq c) := by
    have : nsq w ≤ (n / lam0 * Real.sqrt (nsq c)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (nsq_nonneg c)]
      rw [div_pow] at hw ⊢
      have hl : 0 < lam0 ^ 2 / (n : ℝ) ^ 2 := by positivity
      calc nsq w = (lam0 ^ 2 / n ^ 2 * nsq w) / (lam0 ^ 2 / n ^ 2) := by field_simp
        _ ≤ nsq c / (lam0 ^ 2 / n ^ 2) := by gcongr
        _ = (n : ℝ) ^ 2 / lam0 ^ 2 * nsq c := by field_simp
    calc Real.sqrt (nsq w) ≤ Real.sqrt ((n / lam0 * Real.sqrt (nsq c)) ^ 2) :=
          Real.sqrt_le_sqrt this
      _ = n / lam0 * Real.sqrt (nsq c) := Real.sqrt_sq (by positivity)
  have hskx : Real.sqrt (nsq kx) ≤ Real.sqrt n * κ := by
    rw [← Real.sqrt_sq hκ0, ← Real.sqrt_mul hnr.le]
    exact Real.sqrt_le_sqrt hkx
  have hPhi : PhiOp hG t c x = 1 / (n : ℝ) * (kx ⬝ᵥ w) := rfl
  rw [hPhi, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / n)]
  calc 1 / (n : ℝ) * |kx ⬝ᵥ w| ≤ 1 / n * (Real.sqrt n * κ * (n / lam0 * Real.sqrt (nsq c))) := by
        gcongr
        calc |kx ⬝ᵥ w| ≤ Real.sqrt (nsq kx) * Real.sqrt (nsq w) := hdot
          _ ≤ _ := by gcongr
    _ = κ * Real.sqrt n / lam0 * Real.sqrt (nsq c) := by
        have : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnr.le
        field_simp

/-- `Φ_t` is linear in the target vector. -/
theorem PhiOp_sub (hG : (gram Kf xs).IsHermitian) (t : ℝ) (c c' : Fin n → ℝ) (x : 𝒳) :
    PhiOp hG t c x - PhiOp hG t c' x = PhiOp hG t (c - c') x := by
  unfold PhiOp
  rw [Matrix.mulVec_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]; ring

/-- **Lemma E.13** (NTK part): `‖r^NTK(t)‖ ≤ e^{-λ₀t/n} √n B` when `|Y_i| ≤ B`. -/
theorem lemma_E13_NTK {Y : Fin n → ℝ} {f : ℝ → 𝒳 → ℝ} (hf : IsNTKFlow Kf xs Y f) {lam0 B : ℝ}
    (hA : Coercive ((1 / (n : ℝ)) • gram Kf xs) (lam0 / n)) (hB0 : 0 ≤ B)
    (hB : ∀ i, |Y i| ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (nsq fun i => f t (xs i) - Y i)
      ≤ Real.exp (-(lam0 / n * t)) * (Real.sqrt n * B) := by
  have h1 := nsq_le_of_hasDerivAt hA (residual_hasDerivAt hf) ht
  have hY : nsq (fun i => f 0 (xs i) - Y i) ≤ n * B ^ 2 := by
    simp only [hf.1, zero_sub]
    rw [nsq_eq_sum]
    calc ∑ i, (-Y i) ^ 2 ≤ ∑ _i : Fin n, B ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [neg_sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB i) 2
      _ = n * B ^ 2 := by simp
  have hsq : Real.exp (-(lam0 / n * t)) ^ 2 = Real.exp (-(2 * (lam0 / n) * t)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : nsq (fun i => f t (xs i) - Y i)
      ≤ (Real.exp (-(lam0 / n * t)) * (Real.sqrt n * B)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), hsq]
    calc _ ≤ Real.exp (-(2 * (lam0 / n) * t)) * nsq (fun i => f 0 (xs i) - Y i) := h1
      _ ≤ Real.exp (-(2 * (lam0 / n) * t)) * (n * B ^ 2) := by gcongr
      _ = _ := by ring
  calc Real.sqrt _ ≤ Real.sqrt ((Real.exp (-(lam0 / n * t)) * (Real.sqrt n * B)) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = _ := Real.sqrt_sq (by positivity)

/-- **Lemma E.15**: `|f^NTK_t(x)| ≤ κ B t` for `t ≥ 0` (hence `‖f^NTK_t‖_{L²} ≤ κBt`). -/
theorem lemma_E15 (hn : 0 < n) {Y : Fin n → ℝ} {f : ℝ → 𝒳 → ℝ} (hf : IsNTKFlow Kf xs Y f)
    {lam0 B κ : ℝ} (hlam0 : 0 ≤ lam0) (hA : Coercive ((1 / (n : ℝ)) • gram Kf xs) (lam0 / n))
    (hB0 : 0 ≤ B) (hB : ∀ i, |Y i| ≤ B) (hκ : ∀ x y, |Kf x y| ≤ κ) {t : ℝ} (ht : 0 ≤ t)
    (x : 𝒳) : |f t x| ≤ κ * B * t := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hκ0 : 0 ≤ κ := le_trans (abs_nonneg _) (hκ x x)
  -- derivative bound `|∂_s f_s(x)| ≤ κ B` for `s ≥ 0`
  have hder : ∀ s ∈ Ico (0 : ℝ) t, ‖-(1 / (n : ℝ)) * ∑ i, Kf x (xs i) * (f s (xs i) - Y i)‖
      ≤ κ * B := by
    intro s hs
    set r : Fin n → ℝ := fun i => f s (xs i) - Y i
    set kx : Fin n → ℝ := fun i => Kf x (xs i)
    have hr := lemma_E13_NTK hf hA hB0 hB hs.1
    have hkx : Real.sqrt (nsq kx) ≤ Real.sqrt n * κ := by
      rw [← Real.sqrt_sq hκ0, ← Real.sqrt_mul hnr.le]
      apply Real.sqrt_le_sqrt
      rw [nsq_eq_sum]
      calc ∑ i, kx i ^ 2 ≤ ∑ _i : Fin n, κ ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hκ _ _) 2
        _ = n * κ ^ 2 := by simp
    have hexp : Real.exp (-(lam0 / n * s)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact neg_nonpos.2 (mul_nonneg (by positivity) hs.1)
    have hdot : |kx ⬝ᵥ r| ≤ Real.sqrt (nsq kx) * Real.sqrt (nsq r) := by
      rw [← Real.sqrt_mul (nsq_nonneg _), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (dot_sq_le kx r)
    have hsum : ∑ i, Kf x (xs i) * (f s (xs i) - Y i) = kx ⬝ᵥ r := rfl
    rw [hsum, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 1 / n)]
    calc 1 / (n : ℝ) * |kx ⬝ᵥ r| ≤ 1 / n * ((Real.sqrt n * κ) * (1 * (Real.sqrt n * B))) := by
          gcongr
          calc |kx ⬝ᵥ r| ≤ Real.sqrt (nsq kx) * Real.sqrt (nsq r) := hdot
            _ ≤ (Real.sqrt n * κ) * (Real.exp (-(lam0 / n * s)) * (Real.sqrt n * B)) := by
                gcongr
            _ ≤ (Real.sqrt n * κ) * (1 * (Real.sqrt n * B)) := by gcongr
      _ = κ * B := by
          have h2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hnr.le
          field_simp
          rw [h2]
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => f s x)
    (fun s hs => (hf.2 x s).hasDerivWithinAt) hder t ⟨ht, le_rfl⟩
  simpa [hf.1, Real.norm_eq_abs] using this

end D1

end BilevelNTK
