/-
# Equation (69) and Corollary G.8: the NTK as a kernel on the sphere

The closed form (38) of the NTK, from [27], and a feature map of `K₀` (Moore–Aronszajn [8]) are
hypotheses.

* `kappa0`, `kappa1`, `kappaArc`: `κ₀`, `κ₁` and `κ = u κ₀ + κ₁`, so that `K₀(y, y') = κ(⟨y, y'⟩)`.
* `qnorm`, `xhat_dot`: `q(x) = ‖x̃‖` and `⟨ϕ(x), ϕ(x')⟩ = x̃ᵀx̃'/(‖x̃‖‖x̃'‖) ∈ [-1, 1]`.
* `featureNorm_smul`, `featureNorm_const`: scaling of RKHS norms, and `H(1) = ℝ·1` with
  `‖c·1‖ = |c|`.

Main results
* `eq_69`: Equation (69), `K^NTK(x, x') = ½ q(x) κ(⟨ϕ(x), ϕ(x')⟩) q(x') + 1`.
* `cor_G8`: Corollary G.8, `H^NTK = q · [H(K₀|_{X̂}) ∘ ϕ] + ℝ·1_X`, with
  `‖q·(f ∘ ϕ)‖ = √2 ‖f‖_{H(K₀|_{X̂})}`.
-/
import BilevelNTK.CapMeasure

open Set Real

noncomputable section

namespace BilevelNTK

/-! ## Equation (69) -/

def kappa0 (u : ℝ) : ℝ := (π - arccos u) / π
def kappa1 (u : ℝ) : ℝ := (u * (π - arccos u) + sqrt (1 - u ^ 2)) / π
/-- `κ(u) = u κ₀(u) + κ₁(u)`, so that `K₀(y, y') = κ(⟨y, y'⟩)`. -/
def kappaArc (u : ℝ) : ℝ := u * kappa0 u + kappa1 u

/-- `q(x) = ‖x̃‖`. -/
def qnorm {p : ℕ} (x : Fin p → ℝ) : ℝ := vnorm (augment x)

theorem qnorm_pos {p : ℕ} (x : Fin p → ℝ) : 0 < qnorm x :=
  lt_of_lt_of_le one_pos (one_le_vnorm_augment x)

/-- `⟨ϕ(x), ϕ(x')⟩ = x̃ᵀx̃'/(‖x̃‖‖x̃'‖)`, and it lies in `[-1, 1]`. -/
theorem xhat_dot {p : ℕ} (x x' : Fin p → ℝ) :
    xhat x ⬝ᵥ xhat x' = augment x ⬝ᵥ augment x' / (qnorm x * qnorm x')
      ∧ -1 ≤ xhat x ⬝ᵥ xhat x' ∧ xhat x ⬝ᵥ xhat x' ≤ 1 := by
  have hA : -1 ≠ (0 : ℝ) := by norm_num
  refine ⟨?_, dot_mem_Icc_of_unit (lemma_G7_sphere x (vnorm_sq x).ge).1
    (lemma_G7_sphere x' (vnorm_sq x').ge).1⟩
  have h1 := qnorm_pos x
  have h2 := qnorm_pos x'
  simp only [xhat, smul_dotProduct, dotProduct_smul, smul_eq_mul, qnorm] at *
  field_simp

/-- **Equation (69)**: from the closed form (38) of [27],
`K^NTK(x,x') = ‖x̃‖‖x̃'‖/(2π) (sin φ + (π-φ) cos φ) + (π-φ)/(2π) x̃ᵀx̃' + 1`,
`φ = arccos(x̃ᵀx̃'/(‖x̃‖‖x̃'‖))`, one gets `K^NTK(x,x') = ½ q(x) κ(⟨ϕ(x),ϕ(x')⟩) q(x') + 1`. -/
theorem eq_69 {p : ℕ} (K : (Fin p → ℝ) → (Fin p → ℝ) → ℝ)
    (h38 : ∀ x x', K x x' =
      qnorm x * qnorm x' / (2 * π) * (sin (arccos (augment x ⬝ᵥ augment x' / (qnorm x * qnorm x')))
        + (π - arccos (augment x ⬝ᵥ augment x' / (qnorm x * qnorm x')))
          * cos (arccos (augment x ⬝ᵥ augment x' / (qnorm x * qnorm x'))))
      + (π - arccos (augment x ⬝ᵥ augment x' / (qnorm x * qnorm x'))) / (2 * π)
          * (augment x ⬝ᵥ augment x') + 1)
    (x x' : Fin p → ℝ) :
    K x x' = 1 / 2 * (qnorm x * kappaArc (xhat x ⬝ᵥ xhat x') * qnorm x') + 1 := by
  obtain ⟨hρ, h1, h2⟩ := xhat_dot x x'
  set ρ := xhat x ⬝ᵥ xhat x'
  have hq := qnorm_pos x
  have hq' := qnorm_pos x'
  have hdot : augment x ⬝ᵥ augment x' = qnorm x * qnorm x' * ρ := by
    rw [hρ]; field_simp
  rw [h38, ← hρ, cos_arccos h1 h2, sin_arccos, hdot]
  simp only [kappaArc, kappa0, kappa1]
  have hπ := pi_pos
  field_simp
  ring

/-! ## Feature-map RKHS facts -/

section RKHS

variable {E : Type*} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

open scoped RealInnerProductSpace

theorem featureRep_smul (Ψ : E → W) (c : ℝ) (w : W) :
    featureRep Ψ (c • w) = c • featureRep Ψ w := by
  funext y; simp [featureRep, inner_smul_left]

/-- Scaling (`[8]`, proved here for feature-map RKHSs): `‖c f‖ = |c| ‖f‖`, `c ≠ 0`. -/
theorem featureNorm_smul (Ψ : E → W) {c : ℝ} (hc : c ≠ 0) (f : E → ℝ) :
    featureNorm Ψ (c • f) = |c| * featureNorm Ψ f := by
  unfold featureNorm
  have hset : norm '' {w | featureRep Ψ w = c • f} = (fun r => |c| * r) '' (norm '' {w | featureRep Ψ w = f}) := by
    ext r
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨‖c⁻¹ • w‖, ⟨c⁻¹ • w, ?_, rfl⟩, ?_⟩
      · simp only [mem_setOf_eq] at hw ⊢
        rw [featureRep_smul, hw, smul_smul, inv_mul_cancel₀ hc, one_smul]
      · show |c| * ‖c⁻¹ • w‖ = ‖w‖
        rw [norm_smul, Real.norm_eq_abs, abs_inv, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.2 hc),
          one_mul]
    · intro hr
      obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hr
      refine ⟨c • w, ?_, ?_⟩
      · simp only [mem_setOf_eq] at hw ⊢; rw [featureRep_smul, hw]
      · simp [norm_smul]
  rw [hset]
  by_cases hne : (norm '' {w | featureRep Ψ w = f}).Nonempty
  · have hbdd : BddBelow (norm '' {w | featureRep Ψ w = f}) :=
      ⟨0, by rintro _ ⟨w, _, rfl⟩; exact norm_nonneg _⟩
    have hmono : Monotone fun r : ℝ => |c| * r := fun a b h => mul_le_mul_of_nonneg_left h (abs_nonneg c)
    have hcont : Continuous fun r : ℝ => |c| * r := continuous_const.mul continuous_id
    exact (hmono.map_csInf_of_continuousAt hcont.continuousAt hne hbdd).symm
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, image_empty, Real.sInf_empty, mul_zero]

/-- The constant kernel `k₁ ≡ 1` (feature map `x ↦ 1 ∈ ℝ`) has RKHS `ℝ·1` with `‖c·1‖ = |c|`. -/
theorem featureNorm_const [Nonempty E] (c : ℝ) :
    featureRep (fun _ : E => (1 : ℝ)) c = (fun _ => c) ∧
      featureNorm (fun _ : E => (1 : ℝ)) (fun _ => c) = |c| := by
  have hrep : ∀ w : ℝ, featureRep (fun _ : E => (1 : ℝ)) w = fun _ => w := by
    intro w; funext y; simp [featureRep]
  refine ⟨hrep c, ?_⟩
  unfold featureNorm
  have : {w : ℝ | featureRep (fun _ : E => (1 : ℝ)) w = fun _ => c} = {c} := by
    ext w
    simp only [mem_setOf_eq, mem_singleton_iff, hrep]
    constructor
    · intro h; obtain ⟨y⟩ := ‹Nonempty E›; exact congrFun h y
    · rintro rfl; rfl
  rw [this, image_singleton, csInf_singleton, Real.norm_eq_abs]

end RKHS

/-! ## Corollary G.8 -/

section G8

variable {p : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

open scoped RealInnerProductSpace

/-- `X̂ = ϕ(X)`. -/
def Xhat (X : Set (Fin p → ℝ)) : Set (Fin (p + 1) → ℝ) := xhat '' X

/-- `ϕ|_X : X → X̂`, a surjection. -/
def phiX (X : Set (Fin p → ℝ)) : X → Xhat X := fun x => ⟨xhat x.1, x.1, x.2, rfl⟩

theorem phiX_surjective (X : Set (Fin p → ℝ)) : Function.Surjective (phiX X) := by
  rintro ⟨y, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩

/-- **Corollary G.8**. Let `Ψ₀` be a feature map of `K₀(y,y') = κ(⟨y,y'⟩)` (Moore–Aronszajn, [8]),
restricted to `X̂`, and `k₂ := ½ M_q[ϕ^*K₀]`, `k₁ := 1`. Then
1. `K^NTK = k₂ + k₁` on `X` with `k₂(x,x') = ⟨Ψ₂(x), Ψ₂(x')⟩`, `Ψ₂(x) = (q(x)/√2) Ψ₀(ϕ(x))`;
2. `H(k₂) = q · [H(K₀|_{X̂}) ∘ ϕ]`: `w` represents `x ↦ q(x) f(ϕ(x))` for `k₂` iff it
   represents `√2 f` for `K₀|_{X̂}`, and `‖q·(f∘ϕ)‖_{H(k₂)} = √2 ‖f‖_{H(K₀|_{X̂})}`;
3. `H(k₁) = ℝ·1_X` with `‖c·1_X‖ = |c|`.
By the sum property of RKHSs ([8]) this gives `H^NTK = q · [H(K₀|_{X̂}) ∘ ϕ] + ℝ·1_X`. -/
theorem cor_G8 (X : Set (Fin p → ℝ)) [Nonempty X] (K : (Fin p → ℝ) → (Fin p → ℝ) → ℝ)
    (h69 : ∀ x x', K x x' = 1 / 2 * (qnorm x * kappaArc (xhat x ⬝ᵥ xhat x') * qnorm x') + 1)
    (Ψ₀ : Xhat X → W) (hΨ₀ : ∀ y y' : Xhat X, ⟪Ψ₀ y, Ψ₀ y'⟫ = kappaArc (y.1 ⬝ᵥ y'.1)) :
    let Ψ₂ := pullFeature (fun x : X => qnorm x.1 / sqrt 2) (phiX X) Ψ₀
    (∀ x x' : X, K x x' = ⟪Ψ₂ x, Ψ₂ x'⟫ + ⟪(1 : ℝ), (1 : ℝ)⟫) ∧
    (∀ f : Xhat X → ℝ,
      featureNorm Ψ₂ (fun x => qnorm x.1 * f (phiX X x)) = sqrt 2 * featureNorm Ψ₀ f) ∧
    (∀ c : ℝ, featureNorm (fun _ : X => (1 : ℝ)) (fun _ => c) = |c|) := by
  intro Ψ₂
  have hs2 : 0 < sqrt (2 : ℝ) := by positivity
  refine ⟨fun x x' => ?_, fun f => ?_, fun c => (featureNorm_const c).2⟩
  · rw [lemma_G6_kernel, hΨ₀, h69]
    have h1 : ⟪(1 : ℝ), (1 : ℝ)⟫ = 1 := by simp
    have h2 : sqrt (2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
    simp only [phiX, h1]
    field_simp
    rw [h2]; ring
  · have hg : ∀ x : X, qnorm x.1 / sqrt 2 ≠ 0 := fun x => (div_pos (qnorm_pos _) hs2).ne'
    have e : (fun x : X => qnorm x.1 * f (phiX X x))
        = fun x => qnorm x.1 / sqrt 2 * (sqrt 2 • f) (phiX X x) := by
      funext x; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
    rw [e, lemma_G6_norm (phiX_surjective X) hg, featureNorm_smul _ hs2.ne', abs_of_pos hs2]

end G8

end BilevelNTK
