/-
# Definition G.1 and Theorem G.12 (Step 1): Lipschitz domains on the sphere

[50, Theorem 4.1] (bounded Lipschitz domains are preserved by `C¹` diffeomorphisms defined near
their closure) is the hypothesis `H50`.

* `IsBddLipschitzDomain`: Definition G.1.
* `Sph`, `SphPlus`: the unit sphere `S^p` and the open upper hemisphere `S^p_+`.
* `AnalyticChart`: charts of the maximal real-analytic atlas of `S^p`.
* `HasLipschitzBoundary`: an open subset of `S^p` has Lipschitz boundary if some chart whose domain
  contains its closure maps it to a bounded Lipschitz domain.
* `phiInvChart`: `(ϕ⁻¹, S^p_+)` is such a chart.

Main results
* `chart_independence`: having Lipschitz boundary does not depend on the chart.
* `step1_open`, `step1_closure`, `step1_compact`, `step1_lipschitz`: `X̂ = ϕ(X)` is open in `S^p`,
  compactly contained in `S^p_+` and has Lipschitz boundary.
* `theorem_G12_step1`: Step 1 of Theorem G.12.
-/
import BilevelNTK.KernelG8

open Set Real Topology

noncomputable section

namespace BilevelNTK

open scoped Matrix

/-! ## Definition G.1 -/

/-- **Definition G.1**: `X ⊂ ℝ^{q+1}` is a bounded Lipschitz domain if it is open, bounded,
nonempty, and near each boundary point `x₀`, in an orthonormal coordinate system
`z = Q(x - x₀)` (`QᵀQ = I`), `X` is the region above the graph of a Lipschitz function `γ` and
`∂X` is that graph. -/
def IsBddLipschitzDomain {q : ℕ} (X : Set (Fin (q + 1) → ℝ)) : Prop :=
  IsOpen X ∧ Bornology.IsBounded X ∧ X.Nonempty ∧
  ∀ x₀ ∈ frontier X, ∃ r > 0, ∃ Q : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ, Qᵀ * Q = 1 ∧
    ∃ γ : (Fin q → ℝ) → ℝ, ∃ L ≥ 0, (∀ a b, |γ a - γ b| ≤ L * vnorm (a - b)) ∧
      X ∩ {x | vnorm (x - x₀) < r} =
        {x | vnorm (x - x₀) < r ∧ γ (Fin.init (Q *ᵥ (x - x₀))) < (Q *ᵥ (x - x₀)) (Fin.last q)} ∧
      frontier X ∩ {x | vnorm (x - x₀) < r} =
        {x | vnorm (x - x₀) < r ∧ (Q *ᵥ (x - x₀)) (Fin.last q) = γ (Fin.init (Q *ᵥ (x - x₀)))}

/-! ## The sphere and its analytic charts -/

/-- The unit sphere `S^p ⊂ ℝ^{p+1}`. -/
def Sph (p : ℕ) : Set (Fin (p + 1) → ℝ) := {y | vnorm y = 1}

/-- The open upper hemisphere `S^p_+`. -/
def SphPlus (p : ℕ) : Set (Fin (p + 1) → ℝ) := {y | 0 < y (Fin.last p)} ∩ Sph p

theorem continuous_vnorm {k : ℕ} : Continuous (vnorm (n := k)) := by
  unfold vnorm nsq; exact (continuous_id.dotProduct continuous_id).sqrt

theorem isClosed_Sph (p : ℕ) : IsClosed (Sph p) :=
  isClosed_eq continuous_vnorm continuous_const

theorem isBounded_Sph (p : ℕ) : Bornology.IsBounded (Sph p) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun y hy => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs]
  exact (abs_coord_le_vnorm y i).trans (le_of_eq hy)

/-- A chart of the maximal real-analytic atlas of `S^p`. -/
structure AnalyticChart (p : ℕ) where
  /-- An open set of `ℝ^{p+1}` cutting out the chart domain. -/
  O : Set (Fin (p + 1) → ℝ)
  isOpen_O : IsOpen O
  /-- The chart map, analytic on `O`. -/
  ψ : (Fin (p + 1) → ℝ) → (Fin p → ℝ)
  /-- Its inverse, analytic on `ψ(U)`. -/
  χ : (Fin p → ℝ) → (Fin (p + 1) → ℝ)
  analytic_ψ : AnalyticOnNhd ℝ ψ O
  isOpen_image : IsOpen (ψ '' (O ∩ Sph p))
  analytic_χ : AnalyticOnNhd ℝ χ (ψ '' (O ∩ Sph p))
  left_inv : ∀ y ∈ O ∩ Sph p, χ (ψ y) = y

/-- The chart domain `U = O ∩ S^p`. -/
def AnalyticChart.U {p : ℕ} (c : AnalyticChart p) : Set (Fin (p + 1) → ℝ) := c.O ∩ Sph p

/-- **Lipschitz boundary on the sphere**. -/
def HasLipschitzBoundary {q : ℕ} (Ω : Set (Fin (q + 2) → ℝ)) : Prop :=
  ∃ c : AnalyticChart (q + 1), closure Ω ⊆ c.U ∧ IsBddLipschitzDomain (c.ψ '' Ω)

/-- **[50, Theorem 4.1]** (imported): bounded Lipschitz domains are preserved by `C¹`
diffeomorphisms defined on an open neighborhood of their closure. -/
def H50 (q : ℕ) : Prop :=
  ∀ (Ω W : Set (Fin (q + 1) → ℝ)) (τ τ' : (Fin (q + 1) → ℝ) → (Fin (q + 1) → ℝ)),
    IsOpen W → closure Ω ⊆ W → ContDiffOn ℝ 1 τ W → IsOpen (τ '' W) →
    ContDiffOn ℝ 1 τ' (τ '' W) → (∀ z ∈ W, τ' (τ z) = z) →
    IsBddLipschitzDomain Ω → IsBddLipschitzDomain (τ '' Ω)

section Charts

variable {p : ℕ}

theorem AnalyticChart.U_subset_O (c : AnalyticChart p) : c.U ⊆ c.O := inter_subset_left
theorem AnalyticChart.U_subset_Sph (c : AnalyticChart p) : c.U ⊆ Sph p := inter_subset_right

/-- `ψ₁(U₁ ∩ U₂) = ψ₁(U₁) ∩ χ₁⁻¹(O₂)`, hence it is open. -/
theorem AnalyticChart.image_inter_eq (c₁ c₂ : AnalyticChart p) :
    c₁.ψ '' (c₁.U ∩ c₂.U) = c₁.ψ '' c₁.U ∩ c₁.χ ⁻¹' c₂.O := by
  ext z
  constructor
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    exact ⟨⟨y, hy1, rfl⟩, by simp only [mem_preimage, c₁.left_inv y hy1]; exact hy2.1⟩
  · rintro ⟨⟨y, hy1, rfl⟩, hz⟩
    simp only [mem_preimage, c₁.left_inv y hy1] at hz
    exact ⟨y, ⟨hy1, hz, c₁.U_subset_Sph hy1⟩, rfl⟩

theorem AnalyticChart.isOpen_image_inter (c₁ c₂ : AnalyticChart p) :
    IsOpen (c₁.ψ '' (c₁.U ∩ c₂.U)) := by
  rw [c₁.image_inter_eq c₂]
  exact c₁.analytic_χ.continuousOn.isOpen_inter_preimage c₁.isOpen_image c₂.isOpen_O

/-- The closure of a set contained in the sphere is compact. -/
theorem isCompact_closure_of_subset_Sph {Ω : Set (Fin (p + 1) → ℝ)} (h : Ω ⊆ Sph p) :
    IsCompact (closure Ω) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_closure
    ((isBounded_Sph p).subset (closure_minimal h (isClosed_Sph p)))

/-- `cl(ψ(Ω̂)) ⊂ ψ(cl Ω̂)` when `cl Ω̂ ⊂ U` (the image of a compact set is closed). -/
theorem AnalyticChart.closure_image_subset (c : AnalyticChart p) {Ω : Set (Fin (p + 1) → ℝ)}
    (hΩ : closure Ω ⊆ c.U) : closure (c.ψ '' Ω) ⊆ c.ψ '' closure Ω := by
  have hK : IsCompact (closure Ω) :=
    isCompact_closure_of_subset_Sph ((subset_closure).trans (hΩ.trans c.U_subset_Sph))
  have hKψ : IsCompact (c.ψ '' closure Ω) :=
    hK.image_of_continuousOn (c.analytic_ψ.continuousOn.mono (hΩ.trans c.U_subset_O))
  exact closure_minimal (image_mono subset_closure) hKψ.isClosed

end Charts

/-- **Chart independence** (Step 1 of Theorem G.12): if `cl Ω̂ ⊂ U₁ ∩ U₂` and `ψ₁(Ω̂)` is a bounded
Lipschitz domain, so is `ψ₂(Ω̂)`. The transition `τ₀ = ψ₂ ∘ χ₁` is a real-analytic (hence `C¹`)
diffeomorphism of the open set `ψ₁(U₁ ∩ U₂) ⊃ cl ψ₁(Ω̂)` onto `ψ₂(U₁ ∩ U₂)`. -/
theorem chart_independence {q : ℕ} (h50 : H50 q) (c₁ c₂ : AnalyticChart (q + 1))
    {Ω : Set (Fin (q + 2) → ℝ)} (h₁ : closure Ω ⊆ c₁.U) (h₂ : closure Ω ⊆ c₂.U)
    (hL : IsBddLipschitzDomain (c₁.ψ '' Ω)) : IsBddLipschitzDomain (c₂.ψ '' Ω) := by
  set W := c₁.ψ '' (c₁.U ∩ c₂.U)
  set τ := c₂.ψ ∘ c₁.χ
  set τ' := c₁.ψ ∘ c₂.χ
  have hτ_on : ∀ y ∈ c₁.U, τ (c₁.ψ y) = c₂.ψ y := fun y hy => by
    simp only [τ, Function.comp, c₁.left_inv y hy]
  have hτW : τ '' W = c₂.ψ '' (c₁.U ∩ c₂.U) := by
    rw [image_image]
    exact image_congr fun y hy => hτ_on y hy.1
  have hW : IsOpen W := c₁.isOpen_image_inter c₂
  have hclos : closure (c₁.ψ '' Ω) ⊆ W :=
    (c₁.closure_image_subset h₁).trans (image_mono (subset_inter h₁ h₂))
  have hτ : ContDiffOn ℝ 1 τ W := by
    have hχ : ContDiffOn ℝ 1 c₁.χ W :=
      (c₁.analytic_χ.contDiffOn_of_completeSpace).mono (image_mono inter_subset_left)
    have hψ : ContDiffOn ℝ 1 c₂.ψ c₂.O := c₂.analytic_ψ.contDiffOn_of_completeSpace
    refine hψ.comp hχ ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [c₁.left_inv y hy.1]; exact hy.2.1
  have hτ'W : ContDiffOn ℝ 1 τ' (τ '' W) := by
    rw [hτW]
    have hχ : ContDiffOn ℝ 1 c₂.χ (c₂.ψ '' (c₁.U ∩ c₂.U)) :=
      (c₂.analytic_χ.contDiffOn_of_completeSpace).mono (image_mono inter_subset_right)
    have hψ : ContDiffOn ℝ 1 c₁.ψ c₁.O := c₁.analytic_ψ.contDiffOn_of_completeSpace
    refine hψ.comp hχ ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [c₂.left_inv y hy.2]; exact hy.1.1
  have hopen' : IsOpen (τ '' W) := by
    rw [hτW, inter_comm]; exact c₂.isOpen_image_inter c₁
  have hinv : ∀ z ∈ W, τ' (τ z) = z := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hτ_on y hy.1]
    simp only [τ', Function.comp, c₂.left_inv y hy.2]
  have himg : τ '' (c₁.ψ '' Ω) = c₂.ψ '' Ω := by
    rw [image_image]
    exact image_congr fun y hy => hτ_on y (h₁ (subset_closure hy))
  rw [← himg]
  exact h50 _ W τ τ' hW hclos hτ hopen' hτ'W hinv hL

/-! ## The chart `(ϕ⁻¹, S^p_+)` and Step 1 -/

theorem xhat_mem_SphPlus {p : ℕ} (x : Fin p → ℝ) : xhat x ∈ SphPlus p :=
  ⟨(lemma_G7_sphere x (vnorm_sq x).ge).2.1, (lemma_G7_sphere x (vnorm_sq x).ge).1⟩

theorem phiInv_image_SphPlus {p : ℕ} : phiInv '' SphPlus p = univ := by
  refine eq_univ_of_forall fun x => ⟨xhat x, xhat_mem_SphPlus x, lemma_G7_left_inv x⟩

/-- `(ϕ⁻¹, S^p_+)` is a chart of the maximal real-analytic atlas (Lemma G.7). -/
def phiInvChart (p : ℕ) : AnalyticChart p where
  O := {y | 0 < y (Fin.last p)}
  isOpen_O := isOpen_lt continuous_const (continuous_apply _)
  ψ := phiInv
  χ := xhat
  analytic_ψ := analytic_phiInv.mono fun y hy => (ne_of_gt hy)
  isOpen_image := by
    have : phiInv '' ({y : Fin (p + 1) → ℝ | 0 < y (Fin.last p)} ∩ Sph p) = univ :=
      phiInv_image_SphPlus
    rw [this]; exact isOpen_univ
  analytic_χ := analytic_xhat.mono (subset_univ _)
  left_inv := fun y hy => lemma_G7_right_inv hy.2 hy.1

section Step1

variable {q : ℕ} {X : Set (Fin (q + 1) → ℝ)}

/-- `X̂ = ϕ(X)` is open in `S^p`: `X̂ = O ∩ S^p` with `O = {y_{p+1} > 0, ϕ⁻¹(y) ∈ X}` open. -/
theorem step1_open (hX : IsOpen X) :
    ∃ O, IsOpen O ∧ Xhat X = O ∩ Sph (q + 1) := by
  set H := {y : Fin (q + 2) → ℝ | 0 < y (Fin.last (q + 1))}
  have hH : IsOpen H := isOpen_lt continuous_const (continuous_apply _)
  have hcont : ContinuousOn (phiInv (p := q + 1)) H :=
    (analytic_phiInv.mono fun y hy => ne_of_gt hy).continuousOn
  refine ⟨H ∩ phiInv ⁻¹' X, hcont.isOpen_inter_preimage hH hX, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h := xhat_mem_SphPlus x
    exact ⟨⟨h.1, by simp only [mem_preimage, lemma_G7_left_inv]; exact hx⟩, h.2⟩
  · rintro ⟨⟨hy, hyX⟩, hS⟩
    exact ⟨phiInv y, hyX, lemma_G7_right_inv hS hy⟩

/-- `cl X̂` lies in the closed cap `{y ∈ S^p : y_{p+1} ≥ (1+A²)^{-1/2}}` ⊂ `S^p_+` (Eq. (70)). -/
theorem step1_closure {A : ℝ} (hA : ∀ x ∈ X, nsq x ≤ A ^ 2) :
    closure (Xhat X) ⊆ {y | (sqrt (A ^ 2 + 1))⁻¹ ≤ y (Fin.last (q + 1))} ∩ Sph (q + 1)
      ∧ closure (Xhat X) ⊆ SphPlus (q + 1) := by
  have hcl : IsClosed ({y : Fin (q + 2) → ℝ | (sqrt (A ^ 2 + 1))⁻¹ ≤ y (Fin.last (q + 1))}
      ∩ Sph (q + 1)) :=
    (isClosed_le continuous_const (continuous_apply _)).inter (isClosed_Sph _)
  have h1 : closure (Xhat X) ⊆ {y | (sqrt (A ^ 2 + 1))⁻¹ ≤ y (Fin.last (q + 1))} ∩ Sph (q + 1) := by
    apply closure_minimal _ hcl
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h1, -, h3⟩ := lemma_G7_sphere x (hA x hx)
    exact ⟨h3, h1⟩
  refine ⟨h1, fun y hy => ?_⟩
  obtain ⟨hy1, hy2⟩ := h1 hy
  have : 0 < (sqrt (A ^ 2 + 1))⁻¹ := inv_pos.2 (sqrt_pos.2 (by positivity))
  exact ⟨lt_of_lt_of_le this hy1, hy2⟩

/-- `X̂` is compactly contained in `S^p_+`. -/
theorem step1_compact {A : ℝ} (hA : ∀ x ∈ X, nsq x ≤ A ^ 2) :
    IsCompact (closure (Xhat X)) ∧ closure (Xhat X) ⊆ SphPlus (q + 1) := by
  have h := (step1_closure hA).2
  exact ⟨isCompact_closure_of_subset_Sph
    (subset_closure.trans (h.trans inter_subset_right)), h⟩

/-- `X̂` has Lipschitz boundary, witnessed by the chart `(ϕ⁻¹, S^p_+)`: `ϕ⁻¹(X̂) = X`. -/
theorem step1_lipschitz {A : ℝ} (hA : ∀ x ∈ X, nsq x ≤ A ^ 2) (hX : IsBddLipschitzDomain X) :
    HasLipschitzBoundary (Xhat X) := by
  refine ⟨phiInvChart (q + 1), ?_, ?_⟩
  · have h := (step1_compact hA).2
    intro y hy
    obtain ⟨h1, h2⟩ := h hy
    exact ⟨h1, h2⟩
  · have : (phiInvChart (q + 1)).ψ '' Xhat X = X := by
      show phiInv '' (xhat '' X) = X
      rw [image_image]
      simp [lemma_G7_left_inv]
    rw [this]; exact hX

/-- **Theorem G.12, Step 1**: the three hypotheses of Lemma G.11 hold for `X̂ = ϕ(X)`; moreover,
by `chart_independence`, *every* chart containing `cl X̂` sees a bounded Lipschitz domain. -/
theorem theorem_G12_step1 (h50 : H50 q) {A : ℝ} (hA : ∀ x ∈ X, nsq x ≤ A ^ 2)
    (hX : IsBddLipschitzDomain X) :
    (∃ O, IsOpen O ∧ Xhat X = O ∩ Sph (q + 1)) ∧ HasLipschitzBoundary (Xhat X) ∧
      IsCompact (closure (Xhat X)) ∧ closure (Xhat X) ⊆ SphPlus (q + 1) ∧
      ∀ c : AnalyticChart (q + 1), closure (Xhat X) ⊆ c.U →
        IsBddLipschitzDomain (c.ψ '' Xhat X) := by
  obtain ⟨c₀, hc₀, hL₀⟩ := step1_lipschitz hA hX
  exact ⟨step1_open hX.1, ⟨c₀, hc₀, hL₀⟩, (step1_compact hA).1, (step1_compact hA).2,
    fun c hc => chart_independence h50 c₀ c hc₀ hc hL₀⟩

end Step1

end BilevelNTK
