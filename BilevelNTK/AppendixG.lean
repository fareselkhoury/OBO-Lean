/-
# Lemmas E.4, G.6 and G.7: interpolation spaces and the normalization map

Parseval's identity for the orthonormal eigenbasis (`hParseval`) is a hypothesis.

* `featureRep`, `featureNorm`, `pullFeature`: the RKHS of a feature map `Ψ`, with norm
  `‖f‖ = inf {‖w‖ : ⟨w, Ψ(·)⟩ = f}`, and the pulled-back feature map `x ↦ g(x) Ψ(φ₀(x))`.
* `xhat`, `phiInv`: the map `ϕ(x) = x̃/‖x̃‖` and its inverse `ϕ⁻¹(y) = (y₁, …, y_p)/y_{p+1}`.

Main results
* `lemma_E4_tail`, `lemma_E4`: Lemma E.4 (`f⋆ ∈ [H^NTK]^s` lies in the `L²`-closure of `H^NTK`).
* `lemma_G6_kernel`, `lemma_G6_repset`, `lemma_G6_norm`, `lemma_G6_bij`: Lemma G.6 (`f ↦ g·(f ∘ φ₀)`
  is a norm-preserving bijection `H(k) → H(M_g[φ₀^* k])`).
* `lemma_G7_left_inv`, `lemma_G7_right_inv`, `lemma_G7_sphere`: Lemma G.7 (bijection between `ℝ^p`
  and the open upper hemisphere, and Equation (70)); the real-analyticity is in `Analytic.lean`.
-/
import BilevelNTK.GeneralizationNTK

open Set Real Filter Topology

noncomputable section

namespace BilevelNTK

/-! ## Lemma E.4 -/

/-- Tail estimate of Lemma E.4: `Σ_{i≥n} a_i² λ_i^s ≤ λ₁^s Σ_{i≥n} a_i²` for non-increasing
eigenvalues, and the right-hand side tends to `0`. -/
theorem lemma_E4_tail {a lam : ℕ → ℝ} {s : ℝ} (hs : 0 ≤ s) (hlam0 : ∀ i, 0 ≤ lam i)
    (hlam : Antitone lam) (ha : Summable fun i => a i ^ 2) :
    (∀ n, ∑' i, (a (i + n) * lam (i + n) ^ (s / 2)) ^ 2 ≤ lam 0 ^ s * ∑' i, a (i + n) ^ 2)
      ∧ Tendsto (fun n => lam 0 ^ s * ∑' i, a (i + n) ^ 2) atTop (𝓝 0) := by
  have hterm : ∀ i, (a i * lam i ^ (s / 2)) ^ 2 = a i ^ 2 * lam i ^ s := by
    intro i
    rw [mul_pow, ← rpow_natCast (lam i ^ (s / 2)), ← rpow_mul (hlam0 i)]
    norm_num
  have hle : ∀ i, (a i * lam i ^ (s / 2)) ^ 2 ≤ lam 0 ^ s * a i ^ 2 := by
    intro i
    rw [hterm, mul_comm (lam 0 ^ s)]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (hlam0 i) (hlam (Nat.zero_le i)) hs)
      (sq_nonneg _)
  have hsum2 : Summable fun i => lam 0 ^ s * a i ^ 2 := ha.mul_left _
  refine ⟨fun n => ?_, ?_⟩
  · rw [← tsum_mul_left]
    have hs2 : Summable fun i => lam 0 ^ s * a (i + n) ^ 2 :=
      (summable_nat_add_iff (f := fun i => lam 0 ^ s * a i ^ 2) n).2 hsum2
    have hs1 : Summable fun i => (a (i + n) * lam (i + n) ^ (s / 2)) ^ 2 :=
      Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => hle (i + n)) hs2
    exact Summable.tsum_le_tsum (fun i => hle (i + n)) hs1 hs2
  · have := (tendsto_sum_nat_add fun i => a i ^ 2).const_mul (lam 0 ^ s)
    rw [mul_zero] at this
    exact this

/-- **Lemma E.4**: `f⋆` lies in the closure of `H^NTK` in `L²`. Here `S` is (the image in `L²`
of) `H^NTK`, `h n ∈ S` are the truncations `Σ_{i<n} a_i λ_i^{s/2} e_i`, and Parseval's identity
gives `‖h n - f⋆‖² = Σ_{i≥n} (a_i λ_i^{s/2})²`. -/
theorem lemma_E4 {V : Type*} [NormedAddCommGroup V] {S : Set V} {f : V} {h : ℕ → V}
    {a lam : ℕ → ℝ} {s : ℝ} (hs : 0 ≤ s) (hlam0 : ∀ i, 0 ≤ lam i) (hlam : Antitone lam)
    (ha : Summable fun i => a i ^ 2) (hS : ∀ n, h n ∈ S)
    (hParseval : ∀ n, ‖h n - f‖ ^ 2 = ∑' i, (a (i + n) * lam (i + n) ^ (s / 2)) ^ 2) :
    f ∈ closure S := by
  obtain ⟨hb, ht⟩ := lemma_E4_tail hs hlam0 hlam ha
  apply mem_closure_of_tendsto (f := h) (b := atTop) _ (Eventually.of_forall hS)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n => ‖h n - f‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n => sq_nonneg _) (fun n => (hParseval n).le.trans (hb n)) ht
  have := hsq.sqrt
  simpa [sqrt_sq (norm_nonneg _)] using this

/-! ## Lemma G.6 -/

section G6

variable {E₁ E₂ W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

open scoped RealInnerProductSpace

/-- The representation map `Φ(w) = ⟨w, Ψ(·)⟩` of a feature map `Ψ`. -/
def featureRep (Ψ : E₂ → W) (w : W) : E₂ → ℝ := fun y => ⟪w, Ψ y⟫

/-- The RKHS norm `‖f‖_{H(k)} = inf {‖w‖ : Φ(w) = f}`. -/
def featureNorm (Ψ : E₂ → W) (f : E₂ → ℝ) : ℝ := sInf (norm '' {w | featureRep Ψ w = f})

/-- The feature map `Ψ'(x) = g(x) Ψ(φ₀(x))` of the kernel `M_g[φ₀^* k]`. -/
def pullFeature (g : E₁ → ℝ) (φ₀ : E₁ → E₂) (Ψ : E₂ → W) : E₁ → W := fun x => g x • Ψ (φ₀ x)

theorem lemma_G6_kernel (g : E₁ → ℝ) (φ₀ : E₁ → E₂) (Ψ : E₂ → W) (x x' : E₁) :
    ⟪pullFeature g φ₀ Ψ x, pullFeature g φ₀ Ψ x'⟫ = g x * g x' * ⟪Ψ (φ₀ x), Ψ (φ₀ x')⟫ := by
  simp only [pullFeature, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring

theorem lemma_G6_rep (g : E₁ → ℝ) (φ₀ : E₁ → E₂) (Ψ : E₂ → W) (w : W) :
    featureRep (pullFeature g φ₀ Ψ) w = fun x => g x * featureRep Ψ w (φ₀ x) := by
  funext x; simp only [featureRep, pullFeature, inner_smul_right]

/-- **Lemma G.6, key step**: the set of `w` representing `f` for `k` coincides with the set of
`w` representing `T f = g · (f ∘ φ₀)` for `M_g[φ₀^* k]`. -/
theorem lemma_G6_repset {g : E₁ → ℝ} {φ₀ : E₁ → E₂} (hφ : Function.Surjective φ₀)
    (hg : ∀ x, g x ≠ 0) (Ψ : E₂ → W) (f : E₂ → ℝ) :
    {w | featureRep (pullFeature g φ₀ Ψ) w = fun x => g x * f (φ₀ x)} = {w | featureRep Ψ w = f} := by
  ext w
  simp only [mem_setOf_eq, lemma_G6_rep]
  constructor
  · intro h
    funext y
    obtain ⟨x, rfl⟩ := hφ y
    have := congrFun h x
    exact mul_left_cancel₀ (hg x) this
  · intro h; rw [h]

/-- **Lemma G.6, isometry**: `‖g · (f ∘ φ₀)‖_{H(M_g[φ₀^* k])} = ‖f‖_{H(k)}`. -/
theorem lemma_G6_norm {g : E₁ → ℝ} {φ₀ : E₁ → E₂} (hφ : Function.Surjective φ₀)
    (hg : ∀ x, g x ≠ 0) (Ψ : E₂ → W) (f : E₂ → ℝ) :
    featureNorm (pullFeature g φ₀ Ψ) (fun x => g x * f (φ₀ x)) = featureNorm Ψ f := by
  simp only [featureNorm, lemma_G6_repset hφ hg]

/-- **Lemma G.6, bijectivity**: `T` is injective, and every element `Φ'(w)` of
`H(M_g[φ₀^* k])` is `T(Φ(w))`. -/
theorem lemma_G6_bij {g : E₁ → ℝ} {φ₀ : E₁ → E₂} (hφ : Function.Surjective φ₀)
    (hg : ∀ x, g x ≠ 0) (Ψ : E₂ → W) :
    (∀ f₁ f₂ : E₂ → ℝ, (fun x => g x * f₁ (φ₀ x)) = (fun x => g x * f₂ (φ₀ x)) → f₁ = f₂) ∧
      ∀ w : W, featureRep (pullFeature g φ₀ Ψ) w = fun x => g x * featureRep Ψ w (φ₀ x) := by
  refine ⟨fun f₁ f₂ h => ?_, lemma_G6_rep g φ₀ Ψ⟩
  funext y
  obtain ⟨x, rfl⟩ := hφ y
  exact mul_left_cancel₀ (hg x) (congrFun h x)

end G6

/-! ## Lemma G.7 (algebraic part) -/

/-- `ϕ⁻¹(y) = (y₁, …, y_p)/y_{p+1}`. -/
def phiInv {p : ℕ} (y : Fin (p + 1) → ℝ) : Fin p → ℝ := (y (Fin.last p))⁻¹ • Fin.init y

theorem augment_phiInv {p : ℕ} {y : Fin (p + 1) → ℝ} (hy : 0 < y (Fin.last p)) :
    augment (phiInv y) = (y (Fin.last p))⁻¹ • y := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [augment, phiInv, Fin.snoc_last, inv_mul_cancel₀ hy.ne']
  · simp [augment, phiInv, Fin.snoc_castSucc, Fin.init]

theorem vnorm_smul_of_nonneg {k : ℕ} {c : ℝ} (hc : 0 ≤ c) (v : Fin k → ℝ) :
    vnorm (c • v) = c * vnorm v := by
  unfold vnorm nsq
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, sqrt_mul (by positivity),
    sqrt_mul_self hc]

/-- **Lemma G.7**: `ϕ⁻¹ ∘ ϕ = id` on `ℝ^p`. -/
theorem lemma_G7_left_inv {p : ℕ} (x : Fin p → ℝ) : phiInv (xhat x) = x := by
  have hv : 0 < vnorm (augment x) := lt_of_lt_of_le one_pos (one_le_vnorm_augment x)
  funext i
  simp only [phiInv, xhat, Pi.smul_apply, smul_eq_mul, Fin.init]
  have hv' : vnorm (Fin.snoc x 1 : Fin (p + 1) → ℝ) ≠ 0 := hv.ne'
  simp only [augment, Fin.snoc_last, Fin.snoc_castSucc, mul_one]
  field_simp

/-- **Lemma G.7**: `ϕ ∘ ϕ⁻¹ = id` on the open upper hemisphere `{y ∈ S^p : y_{p+1} > 0}`. -/
theorem lemma_G7_right_inv {p : ℕ} {y : Fin (p + 1) → ℝ} (hy1 : vnorm y = 1)
    (hy : 0 < y (Fin.last p)) : xhat (phiInv y) = y := by
  unfold xhat
  rw [augment_phiInv hy, vnorm_smul_of_nonneg (inv_nonneg.2 hy.le), hy1, mul_one, inv_inv,
    smul_smul, mul_inv_cancel₀ hy.ne', one_smul]

/-- **Lemma G.7**: `ϕ` maps into the unit sphere, into the open upper hemisphere, and
(Equation (70)) `ϕ(x)_{p+1} = (1 + ‖x‖²)^{-1/2} ≥ (1 + A²)^{-1/2}` for `‖x‖ ≤ A`. -/
theorem lemma_G7_sphere {p : ℕ} (x : Fin p → ℝ) {A : ℝ} (hx : nsq x ≤ A ^ 2) :
    vnorm (xhat x) = 1 ∧ 0 < xhat x (Fin.last p) ∧ (sqrt (A ^ 2 + 1))⁻¹ ≤ xhat x (Fin.last p) := by
  have hv : 0 < vnorm (augment x) := lt_of_lt_of_le one_pos (one_le_vnorm_augment x)
  refine ⟨?_, ?_, (xhat_last x hx).2⟩
  · unfold xhat
    rw [vnorm_smul_of_nonneg (inv_nonneg.2 hv.le), inv_mul_cancel₀ hv.ne']
  · rw [(xhat_last x hx).1]
    have : 0 < nsq x + 1 := by linarith [nsq_nonneg x]
    positivity

end BilevelNTK
