/-
# Lemmas I.1–I.3, I.6, I.7 and I.9: auxiliary lemmas

* `lambertW`: the principal branch `W₀` of the Lambert W function on `[0, ∞)`, constructed here
  (it is not in Mathlib), with `lambertW_mul_exp` and `lambertW_eq`.
* `phiI1`, `zI1`, `deltaStar`: the function `φ(δ) = C₁ ln(6/δ)⁴ x^{-α} + C₂ x^γ δ` of Lemma I.1, the
  argument `z` of `W₀` and the minimizer `δ⋆`.

Main results
* `lemma_I1_log`, `lemma_I1_stationary`, `lemma_I1_value`, `lemma_I1_min`: Lemma I.1.
* `lemma_I2`: Lemma I.2, `W₀(x) ≤ ln x` for `x ≥ e`.
* `lemma_I3`: Lemma I.3 (polynomial-in-`ln x` bound on `W₀³(3W₀ + 4)`).
* `lemma_I6_1`, `lemma_I6_2`: Lemma I.6.
* `lemma_I7`: Lemma I.7.
* `lemma_I9`: Lemma I.9.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Real Set

noncomputable section

namespace BilevelNTK

/-! ## The Lambert W function `W₀` on `[0, ∞)` -/

theorem mul_exp_strictMonoOn : StrictMonoOn (fun v : ℝ => v * exp v) (Ici 0) := by
  intro a ha b hb hab
  simp only [mem_Ici] at ha hb
  have h1 : exp a < exp b := exp_lt_exp.2 hab
  have h2 : 0 < exp a := exp_pos a
  nlinarith [exp_pos b]

theorem exists_mul_exp_eq {z : ℝ} (hz : 0 ≤ z) : ∃ v, 0 ≤ v ∧ v * exp v = z := by
  have hc : ContinuousOn (fun v : ℝ => v * exp v) (Icc 0 z) :=
    (continuous_id.mul continuous_exp).continuousOn
  have h0 : (fun v : ℝ => v * exp v) 0 ≤ z := by simp [hz]
  have h1 : z ≤ (fun v : ℝ => v * exp v) z := by
    simp only
    have : 1 ≤ exp z := one_le_exp hz
    nlinarith
  obtain ⟨v, hv, hveq⟩ := intermediate_value_Icc hz hc ⟨h0, h1⟩
  exact ⟨v, hv.1, hveq⟩

/-- The principal branch `W₀ : [0, ∞) → [0, ∞)` of the Lambert W function:
`W₀(z) ≥ 0` and `W₀(z) e^{W₀(z)} = z` (extended by `0` for `z < 0`). -/
def lambertW (z : ℝ) : ℝ :=
  if h : 0 ≤ z then (exists_mul_exp_eq h).choose else 0

theorem lambertW_nonneg (z : ℝ) : 0 ≤ lambertW z := by
  unfold lambertW; split_ifs with h
  · exact (exists_mul_exp_eq h).choose_spec.1
  · exact le_rfl

theorem lambertW_mul_exp {z : ℝ} (hz : 0 ≤ z) : lambertW z * exp (lambertW z) = z := by
  unfold lambertW; rw [dif_pos hz]; exact (exists_mul_exp_eq hz).choose_spec.2

/-- Uniqueness: `W₀(z)` is the only nonnegative solution of `v eᵛ = z`. -/
theorem lambertW_eq {z v : ℝ} (hv : 0 ≤ v) (hvz : v * exp v = z) : lambertW z = v := by
  have hz : 0 ≤ z := by rw [← hvz]; positivity
  exact mul_exp_strictMonoOn.injOn (lambertW_nonneg z) hv ((lambertW_mul_exp hz).trans hvz.symm)

/-- `exp(-W₀(z)) = W₀(z)/z` for `z > 0`. -/
theorem exp_neg_lambertW {z : ℝ} (hz : 0 < z) : exp (-lambertW z) = lambertW z / z := by
  have h := lambertW_mul_exp hz.le
  rw [exp_neg, inv_eq_one_div, div_eq_div_iff (exp_pos _).ne' hz.ne']
  linarith

/-- **Lemma I.2**: `W₀(x) ≤ ln x` for every `x ≥ e`. -/
theorem lemma_I2 {x : ℝ} (hx : exp 1 ≤ x) : lambertW x ≤ log x := by
  have hx0 : 0 < x := lt_of_lt_of_le (exp_pos 1) hx
  by_contra hlt
  push_neg at hlt
  have hlog : 1 ≤ log x := by
    rw [← log_exp 1]; exact log_le_log (exp_pos 1) hx
  have h1 : x < exp (lambertW x) := by
    calc x = exp (log x) := (exp_log hx0).symm
      _ < exp (lambertW x) := exp_lt_exp.2 hlt
  have h2 : 1 < lambertW x := lt_of_le_of_lt hlog hlt
  have h3 := lambertW_mul_exp hx0.le
  nlinarith [exp_pos (lambertW x)]

/-- **Lemma I.3**: for `0 < α < γ`, `κ > 0` and `x ≥ max(e, (e/κ)^{1/α})`,
`W₀³(xᵅκ)(3W₀(xᵅκ)+4) ≤ [4γ³ + 3γ⁴ + 12(γ²+γ³)|ln κ| + (12γ+18γ²)(ln κ)²
                            + (4+12γ)|ln κ|³ + 3(ln κ)⁴] (ln x)⁴`. -/
theorem lemma_I3 {α γ κ x : ℝ} (hα : 0 < α) (hαγ : α < γ) (hκ : 0 < κ) (hxe : exp 1 ≤ x)
    (hxκ : (exp 1 / κ) ^ (1 / α) ≤ x) :
    lambertW (x ^ α * κ) ^ 3 * (3 * lambertW (x ^ α * κ) + 4)
      ≤ (4 * γ ^ 3 + 3 * γ ^ 4 + 12 * (γ ^ 2 + γ ^ 3) * |log κ| + (12 * γ + 18 * γ ^ 2) * log κ ^ 2
          + (4 + 12 * γ) * |log κ| ^ 3 + 3 * log κ ^ 4) * log x ^ 4 := by
  have hx0 : 0 < x := lt_of_lt_of_le (exp_pos 1) hxe
  set L := log x with hLdef
  have hL : 1 ≤ L := by rw [hLdef, ← log_exp 1]; exact log_le_log (exp_pos 1) hxe
  -- `xᵅκ ≥ e`
  have hxa : exp 1 ≤ x ^ α * κ := by
    have h1 : (exp 1 / κ) ≤ x ^ α := by
      have := rpow_le_rpow (by positivity) hxκ hα.le
      rwa [← rpow_mul (by positivity), one_div_mul_cancel hα.ne', rpow_one] at this
    rwa [div_le_iff₀ hκ] at h1
  set w := lambertW (x ^ α * κ)
  have hw0 : 0 ≤ w := lambertW_nonneg _
  have hwle : w ≤ α * L + log κ := by
    have := lemma_I2 hxa
    rwa [log_mul (by positivity) hκ.ne', log_rpow hx0] at this
  set k := |log κ|
  have hk : 0 ≤ k := abs_nonneg _
  have hγ : 0 < γ := hα.trans hαγ
  -- `w ≤ (γ + k) L`
  have hb : w ≤ (γ + k) * L := by
    have : log κ ≤ k := le_abs_self _
    have : α * L ≤ γ * L := by nlinarith
    nlinarith
  set c := γ + k
  have hc : 0 ≤ c := by positivity
  have hw3 : w ^ 3 ≤ c ^ 3 * L ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hw0 hb 3
  have hw4 : w ^ 4 ≤ c ^ 4 * L ^ 4 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hw0 hb 4
  have hL34 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL (by norm_num)
  have hmain : w ^ 3 * (3 * w + 4) ≤ (3 * c ^ 4 + 4 * c ^ 3) * L ^ 4 := by
    have e : w ^ 3 * (3 * w + 4) = 3 * w ^ 4 + 4 * w ^ 3 := by ring
    rw [e]
    have : 4 * w ^ 3 ≤ 4 * c ^ 3 * L ^ 4 := by
      have : c ^ 3 * L ^ 3 ≤ c ^ 3 * L ^ 4 := by gcongr
      linarith
    nlinarith
  have hpoly : 3 * c ^ 4 + 4 * c ^ 3 = 4 * γ ^ 3 + 3 * γ ^ 4 + 12 * (γ ^ 2 + γ ^ 3) * k
      + (12 * γ + 18 * γ ^ 2) * log κ ^ 2 + (4 + 12 * γ) * k ^ 3 + 3 * log κ ^ 4 := by
    have h2 : log κ ^ 2 = k ^ 2 := (sq_abs _).symm
    have h4 : log κ ^ 4 = k ^ 4 := by
      rw [show log κ ^ 4 = (log κ ^ 2) ^ 2 by ring, h2]; ring
    rw [h2, h4]; simp only [c]; ring
  rw [← hpoly]; exact hmain

/-! ## Lemma I.1: the δ-trade-off -/

section LemmaI1

variable {C₁ C₂ α γ x : ℝ}

/-- The function `φ(δ) = C₁ ln(6/δ)⁴ x^{-α} + C₂ x^γ δ` of Lemma I.1. -/
def phiI1 (C₁ C₂ α γ x δ : ℝ) : ℝ := C₁ * log (6 / δ) ^ 4 * x ^ (-α) + C₂ * x ^ γ * δ

/-- The argument `z = x^{(α+γ)/3} (C₂/(18 C₁))^{1/3}` of Lemma I.1. -/
def zI1 (C₁ C₂ α γ x : ℝ) : ℝ := x ^ ((α + γ) / 3) * (C₂ / (18 * C₁)) ^ (1 / 3 : ℝ)

/-- The minimizer `δ⋆ = (108 C₁/C₂) x^{-(α+γ)} W₀³(z)`. -/
def deltaStar (C₁ C₂ α γ x : ℝ) : ℝ :=
  108 * C₁ / C₂ * x ^ (-(α + γ)) * lambertW (zI1 C₁ C₂ α γ x) ^ 3

theorem zI1_cube (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hx : 0 < x) :
    zI1 C₁ C₂ α γ x ^ 3 = C₂ / (18 * C₁) * x ^ (α + γ) := by
  unfold zI1
  rw [mul_pow, ← rpow_natCast, ← rpow_natCast, ← rpow_mul hx.le, ← rpow_mul (by positivity)]
  norm_num
  ring_nf

theorem zI1_pos (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hx : 0 < x) : 0 < zI1 C₁ C₂ α γ x := by
  unfold zI1; positivity

/-- **Lemma I.1, closed form of `δ⋆`**: with `y = 3 W₀(z)`, one has `δ⋆ = 6 e^{-y}`, i.e.
`ln(6/δ⋆) = 3 W₀(z)`. -/
theorem lemma_I1_log (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hx : 0 < x) :
    log (6 / deltaStar C₁ C₂ α γ x) = 3 * lambertW (zI1 C₁ C₂ α γ x) := by
  set z := zI1 C₁ C₂ α γ x
  have hz : 0 < z := zI1_pos hC₁ hC₂ hx
  set W := lambertW z
  have hW := lambertW_mul_exp hz.le
  have hWpos : 0 < W := by
    rcases (lambertW_nonneg z).eq_or_lt with h | h
    · exfalso; rw [← h] at hW; simp at hW; exact hz.ne' hW.symm
    · exact h
  -- `δ⋆ = 6 (W/z)³ = 6 e^{-3W}`
  have hd : deltaStar C₁ C₂ α γ x = 6 * exp (-(3 * W)) := by
    have h3 := zI1_cube hC₁ hC₂ hx (α := α) (γ := γ)
    have hexp : exp (-(3 * W)) = (W / z) ^ 3 := by
      rw [show -(3 * W) = ((3 : ℕ) : ℝ) * (-W) by push_cast; ring, Real.exp_nat_mul,
        exp_neg_lambertW hz]
    rw [hexp, div_pow, h3]
    unfold deltaStar
    rw [rpow_neg hx.le]
    field_simp
    ring
  rw [hd, show 6 / (6 * exp (-(3 * W))) = exp (3 * W) by
    rw [exp_neg]; field_simp, log_exp]

/-- **Lemma I.1, stationarity**: `δ⋆` solves `φ'(δ) = 0`, i.e.
`4 C₁ x^{-α} ln(6/δ⋆)³ / δ⋆ = C₂ x^γ`. -/
theorem lemma_I1_stationary (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hx : 0 < x) :
    4 * C₁ * x ^ (-α) * log (6 / deltaStar C₁ C₂ α γ x) ^ 3 / deltaStar C₁ C₂ α γ x
      = C₂ * x ^ γ := by
  rw [lemma_I1_log hC₁ hC₂ hx]
  unfold deltaStar
  have hz : 0 < zI1 C₁ C₂ α γ x := zI1_pos hC₁ hC₂ hx
  have hW := lambertW_mul_exp hz.le
  have hWpos : 0 < lambertW (zI1 C₁ C₂ α γ x) := by
    rcases (lambertW_nonneg (zI1 C₁ C₂ α γ x)).eq_or_lt with h | h
    · exfalso; rw [← h] at hW; simp at hW; exact hz.ne' hW.symm
    · exact h
  have hxa : x ^ (-(α + γ)) = x ^ (-α) * (x ^ γ)⁻¹ := by
    rw [neg_add, rpow_add hx, rpow_neg hx.le γ]
  rw [hxa]
  have : 0 < x ^ γ := rpow_pos_of_pos hx γ
  have : 0 < x ^ (-α) := rpow_pos_of_pos hx _
  field_simp
  ring

/-- **Lemma I.1, minimum value**: `φ(δ⋆) = 27 C₁ W₀³(z)(3W₀(z)+4) x^{-α}`. -/
theorem lemma_I1_value (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hx : 0 < x) :
    phiI1 C₁ C₂ α γ x (deltaStar C₁ C₂ α γ x)
      = 27 * C₁ * lambertW (zI1 C₁ C₂ α γ x) ^ 3 * (3 * lambertW (zI1 C₁ C₂ α γ x) + 4)
          * x ^ (-α) := by
  have hst := lemma_I1_stationary (α := α) (γ := γ) hC₁ hC₂ hx
  unfold phiI1
  rw [lemma_I1_log hC₁ hC₂ hx] at hst ⊢
  set W := lambertW (zI1 C₁ C₂ α γ x)
  set δ := deltaStar C₁ C₂ α γ x
  have hδ : 0 < δ := by
    have hz := zI1_pos hC₁ hC₂ hx (α := α) (γ := γ)
    have hW := lambertW_mul_exp hz.le
    have hWpos : 0 < W := by
      rcases (lambertW_nonneg (zI1 C₁ C₂ α γ x)).eq_or_lt with h | h
      · exfalso; rw [← h] at hW; simp at hW; exact hz.ne' hW.symm
      · exact h
    simp only [δ, deltaStar]; positivity
  -- from stationarity, `C₂ x^γ δ = 4 C₁ x^{-α} (3W)³`
  have : C₂ * x ^ γ * δ = 4 * C₁ * x ^ (-α) * (3 * W) ^ 3 := by
    rw [← hst]; field_simp
  rw [this]; ring

/-- `φ` is minimized by the stationary point: `φ(δ⋆) ≤ φ(δ)` for every `δ ∈ (0, 6)`
(convexity of `δ ↦ ln(6/δ)⁴` on `(0, 6/e³]` is not needed: we use the tangent inequality of
the convex function `u ↦ u⁴` in `u = ln(6/δ)` together with `ln(6/δ) ≥ ln(6/δ⋆) + 1 - δ/δ⋆`). -/
theorem lemma_I1_min (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hx : 0 < x) {δ : ℝ} (hδ : 0 < δ)
    (hδ6 : δ ≤ 6) :
    phiI1 C₁ C₂ α γ x (deltaStar C₁ C₂ α γ x) ≤ phiI1 C₁ C₂ α γ x δ := by
  have hst := lemma_I1_stationary (α := α) (γ := γ) hC₁ hC₂ hx
  have hlog := lemma_I1_log (α := α) (γ := γ) hC₁ hC₂ hx
  set W := lambertW (zI1 C₁ C₂ α γ x)
  set δs := deltaStar C₁ C₂ α γ x
  have hz := zI1_pos hC₁ hC₂ hx (α := α) (γ := γ)
  have hW := lambertW_mul_exp hz.le
  have hWpos : 0 < W := by
    rcases (lambertW_nonneg (zI1 C₁ C₂ α γ x)).eq_or_lt with h | h
    · exfalso; rw [← h] at hW; simp at hW; exact hz.ne' hW.symm
    · exact h
  have hδs : 0 < δs := by simp only [δs, deltaStar]; positivity
  set y := 3 * W
  have hy : 0 < y := by positivity
  set u := log (6 / δ)
  have hu : 0 ≤ u := log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  -- `u ≥ y + 1 - δ/δs` from `log t ≤ t - 1` with `t = δ/δs`
  have hu1 : y + 1 - δ / δs ≤ u := by
    have := log_le_sub_one_of_pos (div_pos hδ hδs)
    have e : log (6 / δ) = log (6 / δs) - log (δ / δs) := by
      rw [← log_div (by positivity) (by positivity)]; congr 1; field_simp
    simp only [u]; rw [e, hlog]; linarith
  -- tangent inequality for `u ↦ u⁴` at `y`: `u⁴ ≥ y⁴ + 4y³(u - y)` (for `u ≥ 0`, `y > 0`)
  have htan : y ^ 4 + 4 * y ^ 3 * (u - y) ≤ u ^ 4 := by
    have e : u ^ 4 - (y ^ 4 + 4 * y ^ 3 * (u - y)) = (u - y) ^ 2 * ((u + y) ^ 2 + 2 * y ^ 2) := by
      ring
    have : 0 ≤ (u - y) ^ 2 * ((u + y) ^ 2 + 2 * y ^ 2) := by positivity
    linarith
  -- stationarity: `C₂ x^γ = 4 C₁ x^{-α} y³ / δs`
  have hxg : 0 < x ^ γ := rpow_pos_of_pos hx γ
  have hxa : 0 < x ^ (-α) := rpow_pos_of_pos hx _
  set A := C₁ * x ^ (-α)
  have hA : 0 < A := by positivity
  have hst' : C₂ * x ^ γ = 4 * A * y ^ 3 / δs := by
    rw [← hst, hlog]; simp only [A, y]; ring
  unfold phiI1
  rw [hlog]
  have e1 : C₂ * x ^ γ * δs = 4 * A * y ^ 3 := by rw [hst']; field_simp
  have e2 : C₂ * x ^ γ * δ = 4 * A * y ^ 3 * (δ / δs) := by rw [hst']; ring
  have e3 : C₁ * (3 * W) ^ 4 * x ^ (-α) = A * y ^ 4 := by simp only [A, y]; ring
  have e4 : C₁ * u ^ 4 * x ^ (-α) = A * u ^ 4 := by simp only [A]; ring
  rw [e1, e2, e3, e4]
  have h1 : A * (y ^ 4 + 4 * y ^ 3 * (u - y)) ≤ A * u ^ 4 := mul_le_mul_of_nonneg_left htan hA.le
  have h2 : 4 * A * y ^ 3 * (y + 1 - δ / δs) ≤ 4 * A * y ^ 3 * u := by
    apply mul_le_mul_of_nonneg_left hu1; positivity
  nlinarith

end LemmaI1

/-! ## Lemmas I.6, I.7, I.9 -/

/-- **Lemma I.6 (i)**: `ln m ≤ m^α / α` for `m ≥ 1` (in fact for `m > 0`) and `α > 0`. -/
theorem lemma_I6_1 {m α : ℝ} (hm : 0 < m) (hα : 0 < α) : log m ≤ m ^ α / α := by
  have h := add_one_le_exp (α * log m)
  rw [← log_rpow hm, exp_log (rpow_pos_of_pos hm α), log_rpow hm] at h
  rw [le_div_iff₀ hα]
  linarith

/-- **Lemma I.6 (ii)**: `β ln m - m^α ≤ (β/α)(ln(β/α) - 1)` for `m > 0`, `α, β > 0`. -/
theorem lemma_I6_2 {m α β : ℝ} (hm : 0 < m) (hα : 0 < α) (hβ : 0 < β) :
    β * log m - m ^ α ≤ β / α * (log (β / α) - 1) := by
  set u := m ^ α
  have hu : 0 < u := rpow_pos_of_pos hm α
  set c := β / α
  have hc : 0 < c := div_pos hβ hα
  have h := log_le_sub_one_of_pos (div_pos hu hc)
  rw [log_div hu.ne' hc.ne'] at h
  have hlog : β * log m = c * log u := by
    simp only [u, c]; rw [log_rpow hm]; field_simp
  rw [hlog]
  have := mul_le_mul_of_nonneg_left h hc.le
  have e : c * (u / c - 1) = u - c := by field_simp
  rw [e] at this
  linarith

/-- **Lemma I.7**: for `p ≥ 1`, `0 < ϱ ≤ 1`, `τ > 1/2`, `δ ∈ (0,1)` and
`m ≥ max(1, M)` with `M = [u(ln u - 1) + ln(1/δ)]₊^{1/(2τ-1)}`, `u = pϱ/(2τ-1)`, we have
`m^{pϱ} exp(-2 m^{2τ-1}) ≤ δ`. -/
theorem lemma_I7 {p ϱ τ δ m : ℝ} (hp : 1 ≤ p) (hϱ : 0 < ϱ) (hτ : 1 / 2 < τ) (hδ : 0 < δ)
    (hm1 : 1 ≤ m)
    (hmM : (max 0 (p * ϱ / (2 * τ - 1) * (log (p * ϱ / (2 * τ - 1)) - 1) + log (1 / δ)))
      ^ (1 / (2 * τ - 1)) ≤ m) :
    m ^ (p * ϱ) * exp (-2 * m ^ (2 * τ - 1)) ≤ δ := by
  have hm : 0 < m := by linarith
  set α := 2 * τ - 1
  have hα : 0 < α := by simp only [α]; linarith
  set β := p * ϱ
  have hβ : 0 < β := by positivity
  set u := β / α
  -- (76): `m^α ≥ u(ln u - 1) + ln(1/δ)`
  have h76 : u * (log u - 1) + log (1 / δ) ≤ m ^ α := by
    set R := u * (log u - 1) + log (1 / δ)
    by_cases hR : R ≤ 0
    · have : 0 ≤ m ^ α := (rpow_pos_of_pos hm α).le
      linarith
    · push_neg at hR
      have hmax : max 0 R = R := max_eq_right hR.le
      rw [hmax] at hmM
      have := rpow_le_rpow (by positivity) hmM hα.le
      rwa [← rpow_mul hR.le, one_div_mul_cancel hα.ne', rpow_one] at this
  -- (75): `β ln m - 2 m^α ≤ ln δ`
  have h6 := lemma_I6_2 hm hα hβ
  have hlogδ : log (1 / δ) = -log δ := by rw [one_div, log_inv]
  have h75 : β * log m - 2 * m ^ α ≤ log δ := by
    rw [hlogδ] at h76; simp only [u] at h76 h6; linarith
  -- exponentiate
  have : log (m ^ β * exp (-2 * m ^ α)) ≤ log δ := by
    rw [log_mul (rpow_pos_of_pos hm β).ne' (exp_pos _).ne', log_rpow hm, log_exp]
    linarith
  calc m ^ β * exp (-2 * m ^ α) = exp (log (m ^ β * exp (-2 * m ^ α))) :=
        (exp_log (by positivity)).symm
    _ ≤ exp (log δ) := exp_le_exp.2 this
    _ = δ := exp_log hδ

/-- **Lemma I.9**: for `C₁, C₂ > 0` and `m ≥ max((C₁ √12 / C₂)^{24}, 1)`,
`C₁ m^{-1/12} √(ln m) ≤ C₂`. -/
theorem lemma_I9 {C₁ C₂ m : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hm1 : 1 ≤ m)
    (hm : (C₁ * sqrt 12 / C₂) ^ (24 : ℝ) ≤ m) :
    C₁ * m ^ (-(1 / 12 : ℝ)) * sqrt (log m) ≤ C₂ := by
  have hm0 : 0 < m := by linarith
  -- `ln m ≤ 12 m^{1/12}` (Lemma I.6 with α = 1/12)
  have hlog : log m ≤ 12 * m ^ (1 / 12 : ℝ) := by
    have := lemma_I6_1 hm0 (by norm_num : (0 : ℝ) < 1 / 12)
    rw [div_div_eq_mul_div, div_one] at this
    linarith [show m ^ (1 / 12 : ℝ) * 12 = 12 * m ^ (1 / 12 : ℝ) by ring]
  have hsq : sqrt (log m) ≤ sqrt 12 * m ^ (1 / 24 : ℝ) := by
    rw [show m ^ (1 / 24 : ℝ) = sqrt (m ^ (1 / 12 : ℝ)) by
      rw [sqrt_eq_rpow, ← rpow_mul hm0.le]; norm_num, ← sqrt_mul (by norm_num)]
    exact sqrt_le_sqrt hlog
  -- `C₁ √12 m^{-1/24} ≤ C₂`
  have hm24 : C₁ * sqrt 12 / C₂ ≤ m ^ (1 / 24 : ℝ) := by
    have := rpow_le_rpow (by positivity) hm (by norm_num : (0 : ℝ) ≤ 1 / 24)
    rwa [← rpow_mul (by positivity), show (24 : ℝ) * (1 / 24) = 1 by norm_num, rpow_one] at this
  have hpos24 : 0 < m ^ (1 / 24 : ℝ) := rpow_pos_of_pos hm0 _
  have key : C₁ * sqrt 12 ≤ C₂ * m ^ (1 / 24 : ℝ) := by
    rw [div_le_iff₀ hC₂] at hm24; linarith
  have hsplit : m ^ (-(1 / 12 : ℝ)) = (m ^ (1 / 24 : ℝ))⁻¹ * (m ^ (1 / 24 : ℝ))⁻¹ := by
    rw [← rpow_neg hm0.le, ← rpow_add hm0]; norm_num
  have hpos12 : 0 < m ^ (-(1 / 12 : ℝ)) := rpow_pos_of_pos hm0 _
  calc C₁ * m ^ (-(1 / 12 : ℝ)) * sqrt (log m)
      ≤ C₁ * m ^ (-(1 / 12 : ℝ)) * (sqrt 12 * m ^ (1 / 24 : ℝ)) := by gcongr
    _ = C₁ * sqrt 12 * (m ^ (1 / 24 : ℝ))⁻¹ := by rw [hsplit]; field_simp
    _ ≤ C₂ * m ^ (1 / 24 : ℝ) * (m ^ (1 / 24 : ℝ))⁻¹ := by gcongr
    _ = C₂ := by field_simp

end BilevelNTK
