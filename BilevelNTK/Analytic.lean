/-
# Lemma G.7: real-analyticity of the normalization map

Both maps are `C^ω` as compositions of polynomial maps, `√·` on `(0, ∞)` and `t ↦ t⁻¹` on
`t ≠ 0`; Mathlib's `ContDiffAt.analyticAt` turns `C^ω` into analytic. Together with
`lemma_G7_left_inv` and `lemma_G7_right_inv`, this shows that `ϕ` is a real-analytic
diffeomorphism of `ℝ^p` onto the open upper hemisphere.

Main results
* `analytic_xhat`: `ϕ` is real-analytic on `ℝ^p`.
* `analytic_phiInv`: `ϕ⁻¹` is real-analytic on `{y_{p+1} ≠ 0}`.
-/
import BilevelNTK.AppendixG
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set Real

noncomputable section

namespace BilevelNTK

open scoped ContDiff

theorem contDiff_augment {p : ℕ} {n : WithTop ℕ∞} : ContDiff ℝ n (augment (p := p)) := by
  rw [contDiff_pi]
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [augment, Fin.snoc_last]; exact contDiff_const
  · simp only [augment, Fin.snoc_castSucc]; exact contDiff_apply ℝ ℝ i

theorem contDiff_nsq {k : ℕ} {r : WithTop ℕ∞} : ContDiff ℝ r (nsq (n := k)) := by
  have : (nsq (n := k)) = fun v => ∑ i, v i * v i := by
    funext v; simp [nsq, dotProduct]
  rw [this]
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul (contDiff_apply ℝ ℝ i)

/-- `ϕ` is `C^ω` on `ℝ^p`. -/
theorem contDiff_xhat {p : ℕ} : ContDiff ℝ ω (xhat (p := p)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hpos : ∀ x : Fin p → ℝ, nsq (augment x) ≠ 0 := fun x => by
    rw [nsq_augment]; linarith [nsq_nonneg x]
  have hv : ∀ x : Fin p → ℝ, vnorm (augment x) ≠ 0 := fun x =>
    (lt_of_lt_of_le one_pos (one_le_vnorm_augment x)).ne'
  have h1 : ContDiffAt ℝ ω (fun x : Fin p → ℝ => vnorm (augment x)) x := by
    unfold vnorm
    exact (contDiff_nsq.comp contDiff_augment).contDiffAt.sqrt (hpos x)
  exact (h1.inv (hv x)).smul contDiff_augment.contDiffAt

/-- **Lemma G.7**: `ϕ` is real-analytic on `ℝ^p`. -/
theorem analytic_xhat {p : ℕ} : AnalyticOnNhd ℝ (xhat (p := p)) univ :=
  fun _x _ => contDiff_xhat.contDiffAt.analyticAt

/-- **Lemma G.7**: `ϕ⁻¹` is real-analytic wherever `y_{p+1} ≠ 0`, in particular on `S^p_+`. -/
theorem analytic_phiInv {p : ℕ} :
    AnalyticOnNhd ℝ (phiInv (p := p)) {y | y (Fin.last p) ≠ 0} := by
  intro y hy
  have hinit : ContDiff ℝ ω (fun y : Fin (p + 1) → ℝ => Fin.init y) := by
    rw [contDiff_pi]; intro i; exact contDiff_apply ℝ ℝ (Fin.castSucc i)
  have h : ContDiffAt ℝ ω (phiInv (p := p)) y :=
    ((contDiff_apply ℝ ℝ (Fin.last p)).contDiffAt.inv hy).smul hinit.contDiffAt
  exact h.analyticAt

end BilevelNTK
