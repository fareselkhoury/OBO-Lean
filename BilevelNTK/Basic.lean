/-
Copyright (c) 2026. Formalization of "On Generalization in Bilevel Least Squares with
Overparameterized Neural Networks" (El Khoury, Pauwels, Vaiter, Arbel, NeurIPS 2026).

# Convex-analysis toolkit for the convergence analysis

Deterministic facts used in the proofs of Theorem C.5 and Theorem 2.4. We write `lam` for the
paper's `λ` (a reserved word in Lean).

* `inner_le_young`, `norm_add_sq_le_two_mul`: Young's inequality and `‖a + b‖² ≤ 2‖a‖² + 2‖b‖²`.
* `LSmoothOn`, `LSmoothOn.descent_upper`, `LSmoothOn.descent_lower`: `L`-smooth functions and the two-sided descent
  lemma ([72, Lemma 1.2.3]).
* `FeasibleSet`, `proj`: the compact convex feasible set and the Euclidean projection onto it, with
  its variational inequality (`FeasibleSet.proj_vi`) and non-expansiveness
  (`FeasibleSet.proj_nonexpansive`).
* `prox`, `moreau`, `moreauGrad`: the proximal map and the Moreau envelope of Equation (9), with
  the optimality condition (`prox_vi`), inequality (18) (`prox_decrease`) and Lipschitz continuity
  of the proximal map (`prox_lipschitz_aux`, `continuous_prox`).

Main results
* `norm_gradMap_le`, `gradMap_sq_le_moreauGrad_sq`: the comparison between the gradient mapping
  and the gradient of the Moreau envelope that the paper imports from [30, Section 2.2], proved
  here with the sharper constant `3/2`.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Module

open scoped RealInnerProductSpace
open Set

noncomputable section

namespace BilevelNTK

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Elementary real inequalities -/

/-- Young's inequality for inner products: `⟪a, b⟫ ≤ (c/2)‖a‖² + (1/(2c))‖b‖²` for `c > 0`. -/
theorem inner_le_young (a b : E) {c : ℝ} (hc : 0 < c) :
    ⟪a, b⟫ ≤ c / 2 * ‖a‖ ^ 2 + 1 / (2 * c) * ‖b‖ ^ 2 := by
  have h := norm_sub_sq_real (c • a) b
  rw [norm_smul, real_inner_smul_left, Real.norm_eq_abs, abs_of_pos hc] at h
  have h0 : 0 ≤ ‖c • a - b‖ ^ 2 := sq_nonneg _
  have key : c / 2 * ‖a‖ ^ 2 + 1 / (2 * c) * ‖b‖ ^ 2 - ⟪a, b⟫
      = ‖c • a - b‖ ^ 2 / (2 * c) := by
    rw [h]; field_simp; ring
  have : 0 ≤ ‖c • a - b‖ ^ 2 / (2 * c) := div_nonneg h0 (by positivity)
  linarith

/-- `(u + v)² ≤ 2u² + 2v²`. -/
theorem add_sq_le_two_mul (u v : ℝ) : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
  nlinarith [sq_nonneg (u - v)]

/-- `‖u + v‖² ≤ 2‖u‖² + 2‖v‖²` in any normed group. -/
theorem norm_add_sq_le_two_mul {F : Type*} [SeminormedAddCommGroup F] (u v : F) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have h2 : 0 ≤ ‖u + v‖ := norm_nonneg _
  calc ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := by gcongr
    _ ≤ _ := add_sq_le_two_mul _ _

/-- The "let `t → 0⁺`" argument: if `a ≤ b + t c` for every `t ∈ (0, 1]`, then `a ≤ b`. -/
theorem le_of_forall_le_add_mul {a b c : ℝ}
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → a ≤ b + t * c) : a ≤ b := by
  by_contra hab
  push_neg at hab
  set t : ℝ := min 1 ((a - b) / (2 * (|c| + 1))) with ht
  have hpos : 0 < (a - b) / (2 * (|c| + 1)) := by
    apply div_pos <;> [linarith; positivity]
  have ht0 : 0 < t := lt_min one_pos hpos
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ (a - b) / (2 * (|c| + 1)) := min_le_right _ _
  have h1 := h t ht0 ht1
  have h2 : t * c ≤ t * (|c| + 1) := by
    apply mul_le_mul_of_nonneg_left _ ht0.le
    linarith [le_abs_self c]
  have h3 : t * (|c| + 1) ≤ (a - b) / 2 := by
    calc t * (|c| + 1) ≤ (a - b) / (2 * (|c| + 1)) * (|c| + 1) := by
          apply mul_le_mul_of_nonneg_right ht2; positivity
      _ = (a - b) / 2 := by field_simp
  linarith

/-! ## `L`-smooth functions and the descent lemma -/

/-- `F` is `L`-smooth on the open convex set `U`: it is (Fréchet) differentiable on `U` with
gradient `gradF`, and `gradF` is `L`-Lipschitz on `U`. This is exactly what Proposition 2.1 of
the paper establishes for the value function `F(ω) = L_out(h⋆_ω)`. -/
structure LSmoothOn (F : E → ℝ) (gradF : E → E) (U : Set E) (L : ℝ) : Prop where
  isOpen : IsOpen U
  convex : Convex ℝ U
  nonneg : 0 ≤ L
  hasGrad : ∀ x ∈ U, HasFDerivAt F (innerSL ℝ (gradF x)) x
  lip : ∀ x ∈ U, ∀ y ∈ U, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖

namespace LSmoothOn

variable {F : E → ℝ} {gradF : E → E} {U : Set E} {L : ℝ}

theorem continuousOn (h : LSmoothOn F gradF U L) : ContinuousOn F U := fun x hx =>
  (h.hasGrad x hx).continuousAt.continuousWithinAt

/-- Derivative of `F` along the segment `t ↦ x + t • d`. -/
theorem hasDerivAt_line (h : LSmoothOn F gradF U L) {x d : E} {t : ℝ} (hxt : x + t • d ∈ U) :
    HasDerivAt (fun s : ℝ => F (x + s • d)) ⟪gradF (x + t • d), d⟫ t := by
  have hl : HasDerivAt (fun s : ℝ => x + s • d) ((1 : ℝ) • d) t :=
    ((hasDerivAt_id t).smul_const d).const_add x
  have := (h.hasGrad _ hxt).comp_hasDerivAt t hl
  simpa [innerSL_apply_coe] using this

/-- **Descent lemma, upper bound** ([72, Lemma 1.2.3]):
`F y ≤ F x + ⟪∇F x, y - x⟫ + (L/2)‖y - x‖²` for `x, y ∈ U`. -/
theorem descent_upper (h : LSmoothOn F gradF U L) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    F y ≤ F x + ⟪gradF x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
  set d := y - x with hd
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x + t • d ∈ U := fun t ht =>
    h.convex.add_smul_sub_mem hx hy ⟨ht.1, ht.2⟩
  set φ : ℝ → ℝ := fun t => F (x + t • d) - t * ⟪gradF x, d⟫ - L / 2 * t ^ 2 * ‖d‖ ^ 2 with hφ
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ
      (⟪gradF (x + t • d), d⟫ - ⟪gradF x, d⟫ - L * t * ‖d‖ ^ 2) t := by
    intro t ht
    have h1 := h.hasDerivAt_line (hmem t ht)
    have h2 : HasDerivAt (fun s : ℝ => s * ⟪gradF x, d⟫) ⟪gradF x, d⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪gradF x, d⟫
    have h3 : HasDerivAt (fun s : ℝ => L / 2 * s ^ 2 * ‖d‖ ^ 2) (L * t * ‖d‖ ^ 2) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖d‖ ^ 2)
      convert this using 1; push_cast; ring
    exact (h1.sub h2).sub h3
  have hanti : AntitoneOn φ (Icc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
    · intro t ht; exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t (Ioo_subset_Icc_self ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
      have hlip := h.lip _ (hmem t ht') x hx
      have : x + t • d - x = t • d := by abel
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht'.1] at hlip
      have hin : ⟪gradF (x + t • d), d⟫ - ⟪gradF x, d⟫ ≤ L * (t * ‖d‖) * ‖d‖ := by
        rw [← inner_sub_left]
        calc _ ≤ ‖gradF (x + t • d) - gradF x‖ * ‖d‖ := real_inner_le_norm _ _
          _ ≤ L * (t * ‖d‖) * ‖d‖ := by gcongr
      nlinarith
  have := hanti ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩ zero_le_one
  simp only [hφ, zero_smul, add_zero, one_smul, zero_mul, sub_zero, one_mul, one_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
  have hxy : x + d = y := by rw [hd]; abel
  rw [hxy] at this
  linarith

/-- **Descent lemma, lower bound**:
`F x + ⟪∇F x, y - x⟫ - (L/2)‖y - x‖² ≤ F y` for `x, y ∈ U`. -/
theorem descent_lower (h : LSmoothOn F gradF U L) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    F x + ⟪gradF x, y - x⟫ - L / 2 * ‖y - x‖ ^ 2 ≤ F y := by
  set d := y - x with hd
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x + t • d ∈ U := fun t ht =>
    h.convex.add_smul_sub_mem hx hy ⟨ht.1, ht.2⟩
  set φ : ℝ → ℝ := fun t => F (x + t • d) - t * ⟪gradF x, d⟫ + L / 2 * t ^ 2 * ‖d‖ ^ 2 with hφ
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ
      (⟪gradF (x + t • d), d⟫ - ⟪gradF x, d⟫ + L * t * ‖d‖ ^ 2) t := by
    intro t ht
    have h1 := h.hasDerivAt_line (hmem t ht)
    have h2 : HasDerivAt (fun s : ℝ => s * ⟪gradF x, d⟫) ⟪gradF x, d⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪gradF x, d⟫
    have h3 : HasDerivAt (fun s : ℝ => L / 2 * s ^ 2 * ‖d‖ ^ 2) (L * t * ‖d‖ ^ 2) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖d‖ ^ 2)
      convert this using 1; push_cast; ring
    exact (h1.sub h2).add h3
  have hmono : MonotoneOn φ (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    · intro t ht; exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t (Ioo_subset_Icc_self ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
      have hlip := h.lip _ (hmem t ht') x hx
      have : x + t • d - x = t • d := by abel
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht'.1] at hlip
      have hin : -(L * (t * ‖d‖) * ‖d‖) ≤ ⟪gradF (x + t • d), d⟫ - ⟪gradF x, d⟫ := by
        rw [← inner_sub_left]
        have := abs_real_inner_le_norm (gradF (x + t • d) - gradF x) d
        have h4 : ‖gradF (x + t • d) - gradF x‖ * ‖d‖ ≤ L * (t * ‖d‖) * ‖d‖ := by gcongr
        linarith [neg_abs_le ⟪gradF (x + t • d) - gradF x, d⟫]
      nlinarith
  have := hmono ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩ zero_le_one
  simp only [hφ, zero_smul, add_zero, one_smul, zero_mul, sub_zero, one_mul, one_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
  have hxy : x + d = y := by rw [hd]; abel
  rw [hxy] at this
  linarith

end LSmoothOn

/-! ## The feasible set and the Euclidean projection `Π_Ω` -/

/-- Standing assumption on the outer feasible set (paper, below (OBO)):
`Ω ⊂ ℝ^d` is nonempty, compact and convex. -/
structure FeasibleSet (Ω : Set E) : Prop where
  compact : IsCompact Ω
  convex : Convex ℝ Ω
  nonempty : Ω.Nonempty

open Classical in
/-- The Euclidean projection onto `Ω`, defined through its variational characterization
`⟪x - Π x, w - Π x⟫ ≤ 0` for all `w ∈ Ω` (see `proj_spec` and `proj_isMinimizer`). -/
def proj (Ω : Set E) (x : E) : E :=
  if h : ∃ v ∈ Ω, ∀ w ∈ Ω, ⟪x - v, w - v⟫ ≤ 0 then h.choose else x

namespace FeasibleSet

variable {Ω : Set E}

theorem exists_proj (hΩ : FeasibleSet Ω) (x : E) : ∃ v ∈ Ω, ∀ w ∈ Ω, ⟪x - v, w - v⟫ ≤ 0 := by
  obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hΩ.nonempty
    hΩ.compact.isComplete hΩ.convex x
  exact ⟨v, hv, (norm_eq_iInf_iff_real_inner_le_zero hΩ.convex hv).1 hmin⟩

theorem proj_spec (hΩ : FeasibleSet Ω) (x : E) :
    proj Ω x ∈ Ω ∧ ∀ w ∈ Ω, ⟪x - proj Ω x, w - proj Ω x⟫ ≤ 0 := by
  have h := hΩ.exists_proj x
  rw [proj, dif_pos h]
  exact h.choose_spec

theorem proj_mem (hΩ : FeasibleSet Ω) (x : E) : proj Ω x ∈ Ω := (hΩ.proj_spec x).1

/-- Variational inequality for the projection ([22, Proposition 1.3]). -/
theorem proj_vi (hΩ : FeasibleSet Ω) (x : E) {w : E} (hw : w ∈ Ω) :
    ⟪x - proj Ω x, w - proj Ω x⟫ ≤ 0 := (hΩ.proj_spec x).2 w hw

/-- The variational inequality characterizes the projection. -/
theorem proj_eq_of_vi (hΩ : FeasibleSet Ω) {x p : E} (hp : p ∈ Ω)
    (hvi : ∀ w ∈ Ω, ⟪x - p, w - p⟫ ≤ 0) : proj Ω x = p := by
  set q := proj Ω x
  have h1 := hvi q (hΩ.proj_mem x)
  have h2 := hΩ.proj_vi x hp
  have : ‖q - p‖ ^ 2 ≤ 0 := by
    have e : ‖q - p‖ ^ 2 = ⟪x - p, q - p⟫ + ⟪x - q, p - q⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      have : p - q = -(q - p) := by abel
      rw [this, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
      congr 1; abel
    linarith
  have : ‖q - p‖ = 0 := by nlinarith [norm_nonneg (q - p)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- `Π_Ω x` is the point of `Ω` closest to `x`. -/
theorem proj_isMinimizer (hΩ : FeasibleSet Ω) (x : E) :
    ‖x - proj Ω x‖ = ⨅ w : Ω, ‖x - w‖ :=
  (norm_eq_iInf_iff_real_inner_le_zero hΩ.convex (hΩ.proj_mem x)).2 (fun _w hw => hΩ.proj_vi x hw)

theorem proj_of_mem (hΩ : FeasibleSet Ω) {x : E} (hx : x ∈ Ω) : proj Ω x = x :=
  hΩ.proj_eq_of_vi hx (fun w _ => by simp)

/-- `Π_Ω` is non-expansive. -/
theorem proj_nonexpansive (hΩ : FeasibleSet Ω) (x y : E) :
    ‖proj Ω x - proj Ω y‖ ≤ ‖x - y‖ := by
  set p := proj Ω x
  set q := proj Ω y
  have h1 := hΩ.proj_vi x (hΩ.proj_mem y)
  have h2 := hΩ.proj_vi y (hΩ.proj_mem x)
  -- ‖p - q‖² ≤ ⟪x - y, p - q⟫ ≤ ‖x - y‖ ‖p - q‖
  have key : ‖p - q‖ ^ 2 ≤ ‖x - y‖ * ‖p - q‖ := by
    have e : ‖p - q‖ ^ 2 = ⟪x - y, p - q⟫ + ⟪x - p, q - p⟫ + ⟪y - q, p - q⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      have : q - p = -(p - q) := by abel
      rw [this, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left, ← inner_add_left]
      congr 1; abel
    have := real_inner_le_norm (x - y) (p - q)
    linarith
  rcases (norm_nonneg (p - q)).eq_or_lt with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · nlinarith

theorem continuous_proj (hΩ : FeasibleSet Ω) : Continuous (proj Ω) :=
  LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun x y => by
    simpa [dist_eq_norm] using hΩ.proj_nonexpansive x y)

end FeasibleSet

/-- The **gradient mapping** `G_t(ω) = t⁻¹ (ω - Π_Ω(ω - t ∇F(ω)))` ([14, Definition 10.5]),
the near-stationarity measure of the paper. -/
def gradMap (Ω : Set E) (gradF : E → E) (t : ℝ) (ω : E) : E :=
  t⁻¹ • (ω - proj Ω (ω - t • gradF ω))

/-- **Inequality (11)** (Step 1 of Lemma C.4): if `ω⁺ = Π_Ω(ω - η g)` and `u ∈ Ω`, then
`‖u - ω⁺‖² ≤ ‖u - ω‖² - ‖ω⁺ - ω‖² + 2η ⟪g, u - ω⁺⟫`. -/
theorem FeasibleSet.three_point {Ω : Set E} (hΩ : FeasibleSet Ω) (ω g : E) {η : ℝ}
    {u : E} (hu : u ∈ Ω) :
    ‖u - proj Ω (ω - η • g)‖ ^ 2 ≤ ‖u - ω‖ ^ 2 - ‖proj Ω (ω - η • g) - ω‖ ^ 2
      + 2 * η * ⟪g, u - proj Ω (ω - η • g)⟫ := by
  set w := proj Ω (ω - η • g)
  have hvi := hΩ.proj_vi (ω - η • g) hu
  have e1 : ‖u - ω‖ ^ 2 = ‖u - w‖ ^ 2 + 2 * ⟪u - w, w - ω⟫ + ‖w - ω‖ ^ 2 := by
    rw [← norm_add_sq_real]; congr 1; abel_nf
  have e2 : ⟪ω - η • g - w, u - w⟫ = ⟪ω - w, u - w⟫ - η * ⟪g, u - w⟫ := by
    rw [show ω - η • g - w = (ω - w) - η • g by abel, inner_sub_left, real_inner_smul_left]
  have e3 : ⟪u - w, w - ω⟫ = -⟪ω - w, u - w⟫ := by
    rw [real_inner_comm, show w - ω = -(ω - w) by abel, inner_neg_left]
  linarith

/-! ## The Moreau envelope and the proximal map (Equation (9)) -/

open Classical in
/-- The proximal map `prox_{λF}(ω) ∈ argmin_{y ∈ Ω} F(y) + ‖y - ω‖²/(2λ)` (chosen minimizer;
it is unique when `λ L < 1`, see `prox_unique`). -/
def prox (Ω : Set E) (F : E → ℝ) (lam : ℝ) (ω : E) : E :=
  if h : ∃ u ∈ Ω, ∀ y ∈ Ω, F u + ‖u - ω‖ ^ 2 / (2 * lam) ≤ F y + ‖y - ω‖ ^ 2 / (2 * lam)
  then h.choose else ω

/-- The Moreau envelope `F_λ(ω) = min_{y ∈ Ω} F(y) + ‖y - ω‖²/(2λ)`. -/
def moreau (Ω : Set E) (F : E → ℝ) (lam : ℝ) (ω : E) : ℝ :=
  F (prox Ω F lam ω) + ‖prox Ω F lam ω - ω‖ ^ 2 / (2 * lam)

/-- The gradient of the Moreau envelope, `∇F_λ(ω) = λ⁻¹ (ω - prox_{λF}(ω))` (Equation (10)). -/
def moreauGrad (Ω : Set E) (F : E → ℝ) (lam : ℝ) (ω : E) : E :=
  lam⁻¹ • (ω - prox Ω F lam ω)

section Prox

variable {Ω U : Set E} {F : E → ℝ} {gradF : E → E} {L lam : ℝ}

theorem exists_prox (hΩ : FeasibleSet Ω) (hF : ContinuousOn F Ω) (lam : ℝ) (ω : E) :
    ∃ u ∈ Ω, ∀ y ∈ Ω, F u + ‖u - ω‖ ^ 2 / (2 * lam) ≤ F y + ‖y - ω‖ ^ 2 / (2 * lam) := by
  have hc : ContinuousOn (fun y => F y + ‖y - ω‖ ^ 2 / (2 * lam)) Ω :=
    hF.add ((((continuous_id.sub continuous_const).norm).pow 2).div_const _).continuousOn
  obtain ⟨u, hu, hmin⟩ := hΩ.compact.exists_isMinOn hΩ.nonempty hc
  exact ⟨u, hu, fun y hy => hmin hy⟩

theorem prox_spec (hΩ : FeasibleSet Ω) (hF : ContinuousOn F Ω) (lam : ℝ) (ω : E) :
    prox Ω F lam ω ∈ Ω ∧ ∀ y ∈ Ω, moreau Ω F lam ω ≤ F y + ‖y - ω‖ ^ 2 / (2 * lam) := by
  have h := exists_prox hΩ hF lam ω
  unfold moreau prox
  rw [dif_pos h]
  exact h.choose_spec

theorem prox_mem (hΩ : FeasibleSet Ω) (hF : ContinuousOn F Ω) (lam : ℝ) (ω : E) :
    prox Ω F lam ω ∈ Ω := (prox_spec hΩ hF lam ω).1

theorem moreau_le (hΩ : FeasibleSet Ω) (hF : ContinuousOn F Ω) (lam : ℝ) (ω : E)
    {y : E} (hy : y ∈ Ω) : moreau Ω F lam ω ≤ F y + ‖y - ω‖ ^ 2 / (2 * lam) :=
  (prox_spec hΩ hF lam ω).2 y hy

/-- `F_λ(ω) ≤ F(ω)` for `ω ∈ Ω`. -/
theorem moreau_le_self (hΩ : FeasibleSet Ω) (hF : ContinuousOn F Ω) (lam : ℝ) {ω : E}
    (hω : ω ∈ Ω) : moreau Ω F lam ω ≤ F ω := by
  simpa using moreau_le hΩ hF lam ω hω

/-- `F_λ(ω) ≥ F⋆` whenever `F⋆` is a lower bound of `F` on `Ω` and `λ > 0`. -/
theorem le_moreau (hΩ : FeasibleSet Ω) (hF : ContinuousOn F Ω) {lam : ℝ} (hlam : 0 < lam)
    (ω : E) {Fstar : ℝ} (hstar : ∀ y ∈ Ω, Fstar ≤ F y) : Fstar ≤ moreau Ω F lam ω := by
  unfold moreau
  have := hstar _ (prox_mem hΩ hF lam ω)
  have : 0 ≤ ‖prox Ω F lam ω - ω‖ ^ 2 / (2 * lam) := by positivity
  linarith

theorem norm_prox_sub (lam : ℝ) (hlam : 0 < lam) (ω : E) :
    ‖prox Ω F lam ω - ω‖ = lam * ‖moreauGrad Ω F lam ω‖ := by
  unfold moreauGrad
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlam, mul_inv_cancel_left₀ hlam.ne',
    norm_sub_rev]

theorem norm_prox_sub_sq (lam : ℝ) (hlam : 0 < lam) (ω : E) :
    ‖prox Ω F lam ω - ω‖ ^ 2 = lam ^ 2 * ‖moreauGrad Ω F lam ω‖ ^ 2 := by
  rw [norm_prox_sub (F := F) (Ω := Ω) lam hlam ω]; ring

/-- **First-order optimality of the proximal point**: for every `y ∈ Ω`,
`⟪∇F(u) + λ⁻¹(u - ω), y - u⟫ ≥ 0` where `u = prox_{λF}(ω)`. -/
theorem prox_vi (hΩ : FeasibleSet Ω) (hΩU : Ω ⊆ U) (hS : LSmoothOn F gradF U L)
    (hlam : 0 < lam) (ω : E) {y : E} (hy : y ∈ Ω) :
    0 ≤ ⟪gradF (prox Ω F lam ω) + lam⁻¹ • (prox Ω F lam ω - ω), y - prox Ω F lam ω⟫ := by
  have hF : ContinuousOn F Ω := hS.continuousOn.mono hΩU
  set u := prox Ω F lam ω
  have hu : u ∈ Ω := prox_mem hΩ hF lam ω
  set d := y - u
  rw [inner_add_left, real_inner_smul_left]
  set X := ⟪gradF u, d⟫ + lam⁻¹ * ⟪u - ω, d⟫
  set C := L / 2 * ‖d‖ ^ 2 + ‖d‖ ^ 2 / (2 * lam)
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → -X ≤ 0 + t * C := by
    intro t ht0 ht1
    have hz : u + t • d ∈ Ω := hΩ.convex.add_smul_sub_mem hu hy ⟨ht0.le, ht1⟩
    have hmin := moreau_le hΩ hF lam ω hz
    have hdesc := hS.descent_upper (hΩU hu) (hΩU hz)
    have e1 : u + t • d - u = t • d := by abel
    rw [e1, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at hdesc
    have e2 : ‖u + t • d - ω‖ ^ 2 = ‖u - ω‖ ^ 2 + 2 * (t * ⟪u - ω, d⟫) + t ^ 2 * ‖d‖ ^ 2 := by
      rw [show u + t • d - ω = (u - ω) + t • d by abel, norm_add_sq_real, real_inner_smul_right,
        norm_smul, Real.norm_eq_abs, abs_of_pos ht0]; ring
    rw [e2] at hmin
    unfold moreau at hmin
    -- hmin : F u + ‖u-ω‖²/(2λ) ≤ F z + (‖u-ω‖² + 2t⟪u-ω,d⟫ + t²‖d‖²)/(2λ)
    have h3 : 0 ≤ t * (X + t * C) := by
      have : t * (X + t * C) = t * ⟪gradF u, d⟫ + L / 2 * (t * ‖d‖) ^ 2
          + (2 * (t * ⟪u - ω, d⟫) + t ^ 2 * ‖d‖ ^ 2) / (2 * lam) := by
        simp only [X, C]; field_simp; ring
      rw [this]
      have : (‖u - ω‖ ^ 2 + 2 * (t * ⟪u - ω, d⟫) + t ^ 2 * ‖d‖ ^ 2) / (2 * lam)
          = ‖u - ω‖ ^ 2 / (2 * lam) + (2 * (t * ⟪u - ω, d⟫) + t ^ 2 * ‖d‖ ^ 2) / (2 * lam) := by
        ring
      linarith
    have : 0 ≤ X + t * C := nonneg_of_mul_nonneg_right (by linarith) ht0
    linarith
  have := le_of_forall_le_add_mul key
  linarith

/-- **Inequality (18)**: for `ω ∈ Ω` and `u = prox_{λF}(ω)`,
`F(u) - F(ω) ≤ -(λ⁻¹ - L/2) ‖u - ω‖²`. -/
theorem prox_decrease (hΩ : FeasibleSet Ω) (hΩU : Ω ⊆ U) (hS : LSmoothOn F gradF U L)
    (hlam : 0 < lam) {ω : E} (hω : ω ∈ Ω) :
    F (prox Ω F lam ω) - F ω ≤ -(lam⁻¹ - L / 2) * ‖prox Ω F lam ω - ω‖ ^ 2 := by
  have hF : ContinuousOn F Ω := hS.continuousOn.mono hΩU
  set u := prox Ω F lam ω
  have hu : u ∈ Ω := prox_mem hΩ hF lam ω
  have hvi := prox_vi hΩ hΩU hS hlam ω hω
  rw [inner_add_left, real_inner_smul_left] at hvi
  have e : ⟪u - ω, ω - u⟫ = -‖u - ω‖ ^ 2 := by
    rw [show ω - u = -(u - ω) by abel, inner_neg_right, real_inner_self_eq_norm_sq]
  rw [e] at hvi
  have hlow := hS.descent_lower (hΩU hu) (hΩU hω)
  rw [show ‖ω - u‖ = ‖u - ω‖ from norm_sub_rev _ _] at hlow
  nlinarith

/-- Two proximal points coincide when `λ L < 1` (uniqueness of `prox_{λF}`), and more generally
the proximal map is `(1 - λL)⁻¹`-Lipschitz: `(1 - λL) ‖prox x - prox y‖ ≤ ‖x - y‖`. -/
theorem prox_lipschitz_aux (hΩ : FeasibleSet Ω) (hΩU : Ω ⊆ U) (hS : LSmoothOn F gradF U L)
    (hlam : 0 < lam) (x y : E) :
    (1 - lam * L) * ‖prox Ω F lam x - prox Ω F lam y‖ ≤ ‖x - y‖ := by
  have hF : ContinuousOn F Ω := hS.continuousOn.mono hΩU
  have h1 := prox_vi hΩ hΩU hS hlam x (prox_mem hΩ hF lam y)
  have h2 := prox_vi hΩ hΩU hS hlam y (prox_mem hΩ hF lam x)
  set p := prox Ω F lam x with hpdef
  set q := prox Ω F lam y with hqdef
  have hp : p ∈ Ω := prox_mem hΩ hF lam x
  have hq : q ∈ Ω := prox_mem hΩ hF lam y
  rw [inner_add_left, real_inner_smul_left] at h1 h2
  -- add the two inequalities
  have hsum : lam⁻¹ * ‖p - q‖ ^ 2 ≤ ⟪gradF p - gradF q, q - p⟫ + lam⁻¹ * ⟪x - y, p - q⟫ := by
    have e1 : ⟪gradF p, q - p⟫ + ⟪gradF q, p - q⟫ = ⟪gradF p - gradF q, q - p⟫ := by
      rw [inner_sub_left, show p - q = -(q - p) by abel, inner_neg_right]; ring
    have e2 : ⟪p - x, q - p⟫ + ⟪q - y, p - q⟫ = ⟪x - y, p - q⟫ - ‖p - q‖ ^ 2 := by
      rw [show q - p = -(p - q) by abel, inner_neg_right, neg_add_eq_sub, ← inner_sub_left,
        show q - y - (p - x) = (x - y) - (p - q) by abel, inner_sub_left,
        real_inner_self_eq_norm_sq]
    have e3 : lam⁻¹ * ⟪p - x, q - p⟫ + lam⁻¹ * ⟪q - y, p - q⟫
        = lam⁻¹ * ⟪x - y, p - q⟫ - lam⁻¹ * ‖p - q‖ ^ 2 := by rw [← mul_add, e2, mul_sub]
    linarith [e1, e3]
  have hg : ⟪gradF p - gradF q, q - p⟫ ≤ L * ‖p - q‖ ^ 2 := by
    calc ⟪gradF p - gradF q, q - p⟫ ≤ ‖gradF p - gradF q‖ * ‖q - p‖ := real_inner_le_norm _ _
      _ ≤ L * ‖p - q‖ * ‖q - p‖ := by gcongr; exact hS.lip p (hΩU hp) q (hΩU hq)
      _ = L * ‖p - q‖ ^ 2 := by rw [norm_sub_rev q p]; ring
  have hxy : ⟪x - y, p - q⟫ ≤ ‖x - y‖ * ‖p - q‖ := real_inner_le_norm _ _
  have key : (1 - lam * L) * ‖p - q‖ ^ 2 ≤ ‖x - y‖ * ‖p - q‖ := by
    have h3 : lam⁻¹ * ‖p - q‖ ^ 2 ≤ L * ‖p - q‖ ^ 2 + lam⁻¹ * (‖x - y‖ * ‖p - q‖) := by
      have := mul_le_mul_of_nonneg_left hxy (inv_nonneg.2 hlam.le)
      linarith
    have hinv : ∀ z : ℝ, lam * (lam⁻¹ * z) = z := fun z => by field_simp
    have h4 := mul_le_mul_of_nonneg_left h3 hlam.le
    rw [mul_add, hinv, hinv] at h4
    nlinarith
  rcases (norm_nonneg (p - q)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · have : (1 - lam * L) * ‖p - q‖ * ‖p - q‖ ≤ ‖x - y‖ * ‖p - q‖ := by nlinarith
    exact le_of_mul_le_mul_right this hpos

/-- **Uniqueness of the proximal point** when `λ L < 1`: every minimizer equals `prox_{λF}(ω)`.
This justifies speaking of *the* proximal map and of `∇F_λ` as in Equation (10). -/
theorem prox_unique (hΩ : FeasibleSet Ω) (hΩU : Ω ⊆ U) (hS : LSmoothOn F gradF U L)
    (hlam : 0 < lam) (hlamL : lam * L < 1) (ω : E) {v : E} (hv : v ∈ Ω)
    (hvmin : ∀ y ∈ Ω, F v + ‖v - ω‖ ^ 2 / (2 * lam) ≤ F y + ‖y - ω‖ ^ 2 / (2 * lam)) :
    v = prox Ω F lam ω := by
  -- `v` satisfies the same first-order condition; compare with `prox`.
  have hF : ContinuousOn F Ω := hS.continuousOn.mono hΩU
  have h1 := prox_vi hΩ hΩU hS hlam ω hv
  set u := prox Ω F lam ω with hu_def
  have hu : u ∈ Ω := prox_mem hΩ hF lam ω
  -- first-order condition for `v`: reuse `prox_vi` through the definition of `prox` at a set
  -- where `v` is the chosen point is not possible, so redo the argument with `moreau` replaced
  -- by the value at `v`.
  have hviv : ∀ y ∈ Ω, 0 ≤ ⟪gradF v + lam⁻¹ • (v - ω), y - v⟫ := by
    intro y hy
    set d := y - v
    rw [inner_add_left, real_inner_smul_left]
    set X := ⟪gradF v, d⟫ + lam⁻¹ * ⟪v - ω, d⟫
    set C := L / 2 * ‖d‖ ^ 2 + ‖d‖ ^ 2 / (2 * lam)
    have key : ∀ t : ℝ, 0 < t → t ≤ 1 → -X ≤ 0 + t * C := by
      intro t ht0 ht1
      have hz : v + t • d ∈ Ω := hΩ.convex.add_smul_sub_mem hv hy ⟨ht0.le, ht1⟩
      have hmin := hvmin _ hz
      have hdesc := hS.descent_upper (hΩU hv) (hΩU hz)
      have e1 : v + t • d - v = t • d := by abel
      rw [e1, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at hdesc
      have e2 : ‖v + t • d - ω‖ ^ 2 = ‖v - ω‖ ^ 2 + 2 * (t * ⟪v - ω, d⟫) + t ^ 2 * ‖d‖ ^ 2 := by
        rw [show v + t • d - ω = (v - ω) + t • d by abel, norm_add_sq_real,
          real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]; ring
      rw [e2] at hmin
      have h3 : 0 ≤ t * (X + t * C) := by
        have : t * (X + t * C) = t * ⟪gradF v, d⟫ + L / 2 * (t * ‖d‖) ^ 2
            + (2 * (t * ⟪v - ω, d⟫) + t ^ 2 * ‖d‖ ^ 2) / (2 * lam) := by
          simp only [X, C]; field_simp; ring
        rw [this]
        have : (‖v - ω‖ ^ 2 + 2 * (t * ⟪v - ω, d⟫) + t ^ 2 * ‖d‖ ^ 2) / (2 * lam)
            = ‖v - ω‖ ^ 2 / (2 * lam) + (2 * (t * ⟪v - ω, d⟫) + t ^ 2 * ‖d‖ ^ 2) / (2 * lam) := by
          ring
        linarith
      have : 0 ≤ X + t * C := nonneg_of_mul_nonneg_right (by linarith) ht0
      linarith
    have := le_of_forall_le_add_mul key
    linarith
  have h2 := hviv u hu
  rw [inner_add_left, real_inner_smul_left] at h1 h2
  have e1 : ⟪gradF u, v - u⟫ + ⟪gradF v, u - v⟫ = ⟪gradF u - gradF v, v - u⟫ := by
    rw [inner_sub_left, show u - v = -(v - u) by abel, inner_neg_right]; ring
  have e2 : ⟪u - ω, v - u⟫ + ⟪v - ω, u - v⟫ = -‖u - v‖ ^ 2 := by
    rw [show v - u = -(u - v) by abel, inner_neg_right, neg_add_eq_sub, ← inner_sub_left,
      show v - ω - (u - ω) = -(u - v) by abel, inner_neg_left, real_inner_self_eq_norm_sq]
  have e3 : lam⁻¹ * ⟪u - ω, v - u⟫ + lam⁻¹ * ⟪v - ω, u - v⟫ = -(lam⁻¹ * ‖u - v‖ ^ 2) := by
    rw [← mul_add, e2, mul_neg]
  have hg : ⟪gradF u - gradF v, v - u⟫ ≤ L * ‖u - v‖ ^ 2 := by
    calc _ ≤ ‖gradF u - gradF v‖ * ‖v - u‖ := real_inner_le_norm _ _
      _ ≤ L * ‖u - v‖ * ‖v - u‖ := by gcongr; exact hS.lip u (hΩU hu) v (hΩU hv)
      _ = L * ‖u - v‖ ^ 2 := by rw [norm_sub_rev v u]; ring
  have hsum : lam⁻¹ * ‖u - v‖ ^ 2 ≤ L * ‖u - v‖ ^ 2 := by linarith [e1, e3]
  have hsum' : ‖u - v‖ ^ 2 ≤ lam * L * ‖u - v‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsum hlam.le
    rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul, ← mul_assoc] at this
  have : ‖u - v‖ ^ 2 = 0 := by
    have h0 : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _
    nlinarith
  have : u - v = 0 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    exact norm_eq_zero.1 this
  exact (sub_eq_zero.1 this).symm

theorem continuous_prox (hΩ : FeasibleSet Ω) (hΩU : Ω ⊆ U) (hS : LSmoothOn F gradF U L)
    (hlam : 0 < lam) (hlamL : lam * L < 1) : Continuous (prox Ω F lam) := by
  have hc : 0 < 1 - lam * L := by linarith
  refine LipschitzWith.continuous (K := ⟨(1 - lam * L)⁻¹, by positivity⟩)
    (LipschitzWith.of_dist_le_mul fun x y => ?_)
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mk]
  have := prox_lipschitz_aux hΩ hΩU hS hlam x y
  rw [inv_mul_eq_div, le_div_iff₀ hc]
  linarith

/-- **Gradient mapping vs. Moreau envelope** (the comparison imported in the paper from
[30, Section 2.2]): for `L > 0` and `ω ∈ Ω`,
`‖G_{1/L}(ω)‖ ≤ (3/2) ‖∇F_{1/(2L)}(ω)‖`.
(The paper uses the weaker constant `(3/2)(1 + 1/√2)`; see `gradMap_sq_le_moreauGrad_sq`.) -/
theorem norm_gradMap_le (hΩ : FeasibleSet Ω) (hΩU : Ω ⊆ U) (hS : LSmoothOn F gradF U L)
    (hL : 0 < L) {ω : E} (hω : ω ∈ Ω) :
    ‖gradMap Ω gradF (1 / L) ω‖ ≤ 3 / 2 * ‖moreauGrad Ω F (1 / (2 * L)) ω‖ := by
  have hF : ContinuousOn F Ω := hS.continuousOn.mono hΩU
  set lam : ℝ := 1 / (2 * L) with hlamdef
  have hlam : 0 < lam := by positivity
  set t : ℝ := 1 / L with htdef
  set u := prox Ω F lam ω
  have hu : u ∈ Ω := prox_mem hΩ hF lam ω
  -- `u` is a fixed point of the projected step with step `t`
  have hfix : proj Ω (u - t • (gradF u + lam⁻¹ • (u - ω))) = u := by
    apply hΩ.proj_eq_of_vi hu
    intro w hw
    have := prox_vi hΩ hΩU hS hlam ω hw
    rw [show u - t • (gradF u + lam⁻¹ • (u - ω)) - u = -(t • (gradF u + lam⁻¹ • (u - ω))) by abel,
      inner_neg_left, real_inner_smul_left]
    have ht : 0 < t := by positivity
    nlinarith
  set ωp := proj Ω (ω - t • gradF ω)
  have hne := hΩ.proj_nonexpansive (ω - t • gradF ω) (u - t • (gradF u + lam⁻¹ • (u - ω)))
  rw [hfix] at hne
  -- the argument of the norm equals `-(ω - u) - t (∇F ω - ∇F u)` since `t / λ = 2`
  have htl : t * lam⁻¹ = 2 := by
    simp only [htdef, hlamdef]; field_simp
  have e : ω - t • gradF ω - (u - t • (gradF u + lam⁻¹ • (u - ω)))
      = -(ω - u) - t • (gradF ω - gradF u) := by
    rw [smul_add, smul_smul, htl]; module
  rw [e] at hne
  have hg := hS.lip ω (hΩU hω) u (hΩU hu)
  have hb : ‖-(ω - u) - t • (gradF ω - gradF u)‖ ≤ 2 * ‖ω - u‖ := by
    calc _ ≤ ‖-(ω - u)‖ + ‖t • (gradF ω - gradF u)‖ := norm_sub_le _ _
      _ = ‖ω - u‖ + t * ‖gradF ω - gradF u‖ := by
          rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      _ ≤ ‖ω - u‖ + t * (L * ‖ω - u‖) := by gcongr
      _ = 2 * ‖ω - u‖ := by
          rw [htdef, one_div, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]; ring
  have h3 : ‖ω - ωp‖ ≤ 3 * ‖ω - u‖ := by
    calc ‖ω - ωp‖ = ‖(ω - u) + (u - ωp)‖ := by congr 1; abel
      _ ≤ ‖ω - u‖ + ‖u - ωp‖ := norm_add_le _ _
      _ ≤ ‖ω - u‖ + 2 * ‖ω - u‖ := by rw [norm_sub_rev u ωp]; linarith
      _ = 3 * ‖ω - u‖ := by ring
  have hG : ‖gradMap Ω gradF t ω‖ = L * ‖ω - ωp‖ := by
    show ‖t⁻¹ • (ω - ωp)‖ = _
    rw [norm_smul, Real.norm_eq_abs, htdef, one_div, inv_inv, abs_of_pos hL]
  have hM : ‖ω - u‖ = lam * ‖moreauGrad Ω F lam ω‖ := by
    rw [norm_sub_rev]; exact norm_prox_sub lam hlam ω
  calc ‖gradMap Ω gradF t ω‖ = L * ‖ω - ωp‖ := hG
    _ ≤ L * (3 * ‖ω - u‖) := by gcongr
    _ = L * (3 * (lam * ‖moreauGrad Ω F lam ω‖)) := by rw [hM]
    _ = 3 / 2 * ‖moreauGrad Ω F lam ω‖ := by rw [hlamdef]; field_simp

/-- Squared version with the paper's constant `c₀ = (9/4)(3/2 + √2) = ((3/2)(1 + 1/√2))²`. -/
theorem gradMap_sq_le_moreauGrad_sq (hΩ : FeasibleSet Ω) (hΩU : Ω ⊆ U)
    (hS : LSmoothOn F gradF U L) (hL : 0 < L) {ω : E} (hω : ω ∈ Ω) :
    ‖gradMap Ω gradF (1 / L) ω‖ ^ 2
      ≤ 9 / 4 * (3 / 2 + Real.sqrt 2) * ‖moreauGrad Ω F (1 / (2 * L)) ω‖ ^ 2 := by
  have h := norm_gradMap_le hΩ hΩU hS hL hω
  have h0 := norm_nonneg (gradMap Ω gradF (1 / L) ω)
  have h1 : ‖gradMap Ω gradF (1 / L) ω‖ ^ 2 ≤ 9 / 4 * ‖moreauGrad Ω F (1 / (2 * L)) ω‖ ^ 2 := by
    nlinarith
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have : 9 / 4 * ‖moreauGrad Ω F (1 / (2 * L)) ω‖ ^ 2
      ≤ 9 / 4 * (3 / 2 + Real.sqrt 2) * ‖moreauGrad Ω F (1 / (2 * L)) ω‖ ^ 2 := by
    have := sq_nonneg ‖moreauGrad Ω F (1 / (2 * L)) ω‖
    nlinarith
  linarith

end Prox

end BilevelNTK
