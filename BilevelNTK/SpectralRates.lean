/-
# Definition E.11 and Lemma E.21: spectral decay, effective dimension and the NTK rate

* `HasDecayRate`: Definition E.11. Lemma E.12, which gives this decay for the NTK, is a
  hypothesis (it rests on [62], [45] and Theorem G.12).
* `stepF`, `integral_stepF_le`, `sum_min_le`: the comparison of
  `Σ_i min(1, k₂ i^{-β}/λ)` with `∫₀^∞ min(1, k₂ x^{-β}/λ) dx = β/(β - 1) (k₂/λ)^{1/β}`.
* `HE20`: Corollary E.20, imported from [63, Corollary 4.4], with its four assumptions (bounded
  kernel, moment condition, source condition, capacity condition) as explicit premises.

Main results
* `effective_dim_bound`, `capacity_of_decay`: the capacity condition,
  `d_eff(λ) ≤ β/(β - 1) k₂^{1/β} λ^{-1/β}`.
* `capacity_const_eq`: `c_γ = (p + 1) k₂^{p/(p+1)}` for `β = (p + 1)/p`.
* `moment_condition`: the moment condition from `|y| ≤ B`.
* `E21_exponents`: the identification of the stopping time and of the rate exponents.
* `lemma_E21`: Lemma E.21.
-/
import BilevelNTK.EigenLower
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set Real intervalIntegral
open scoped Interval

noncomputable section

namespace BilevelNTK

/-! ## Definition E.11 -/

/-- **Definition E.11**: the (non-increasing, nonzero) eigenvalues `(λ_i)_{i ≥ 1}` — indexed here
by `i : ℕ` standing for `i + 1` — decay at rate `β > 1`: `k₁ i^{-β} ≤ λ_i ≤ k₂ i^{-β}`. -/
def HasDecayRate (lam : ℕ → ℝ) (β k₁ k₂ : ℝ) : Prop :=
  1 < β ∧ 0 < k₁ ∧ 0 < k₂ ∧
    ∀ i : ℕ, k₁ * ((i : ℝ) + 1) ^ (-β) ≤ lam i ∧ lam i ≤ k₂ * ((i : ℝ) + 1) ^ (-β)

/-! ## The integral comparison -/

/-- The non-increasing majorant `x ↦ 1` for `x ≤ x₀`, `x ↦ c x^{-β}` for `x > x₀`, which equals
`min(1, c x^{-β})` on `(0, ∞)` when `c = x₀^β`. -/
def stepF (x₀ c β : ℝ) (x : ℝ) : ℝ := if x ≤ x₀ then 1 else c * x ^ (-β)

theorem rpow_mul_rpow_neg_self {x β : ℝ} (hx : 0 < x) : x ^ β * x ^ (-β) = 1 := by
  rw [← rpow_add hx, add_neg_cancel, rpow_zero]

theorem stepF_antitone {x₀ β : ℝ} (hx₀ : 0 < x₀) (hβ : 0 < β) :
    AntitoneOn (stepF x₀ (x₀ ^ β) β) (Ici 0) := by
  intro a ha b hb hab
  simp only [stepF]
  by_cases hb' : b ≤ x₀
  · rw [if_pos hb', if_pos (hab.trans hb')]
  · rw [if_neg hb']
    have hbx : x₀ < b := lt_of_not_ge hb'
    by_cases ha' : a ≤ x₀
    · rw [if_pos ha']
      calc x₀ ^ β * b ^ (-β) ≤ x₀ ^ β * x₀ ^ (-β) :=
            mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_nonpos hx₀ hbx.le (by linarith))
              (by positivity)
        _ = 1 := rpow_mul_rpow_neg_self hx₀
    · rw [if_neg ha']
      have hax : x₀ < a := lt_of_not_ge ha'
      exact mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_nonpos (hx₀.trans hax) hab (by linarith)) (by positivity)

theorem stepF_nonneg {x₀ c β : ℝ} (hc : 0 ≤ c) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ stepF x₀ c β x := by
  unfold stepF; split_ifs
  · exact zero_le_one
  · exact mul_nonneg hc (rpow_nonneg hx _)

theorem stepF_intervalIntegrable {x₀ β : ℝ} (hx₀ : 0 < x₀) (hβ : 0 < β) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : IntervalIntegrable (stepF x₀ (x₀ ^ β) β) volume a b := by
  apply AntitoneOn.intervalIntegrable
  apply (stepF_antitone hx₀ hβ).mono
  intro x hx
  rw [uIcc, mem_Icc] at hx
  exact le_trans (le_min ha hb) hx.1

/-- `∫₀^N stepF ≤ β/(β-1) x₀` (the integral `∫₀^∞ min(1, c x^{-β}) dx = x₀ + x₀/(β-1)`). -/
theorem integral_stepF_le {x₀ β N : ℝ} (hx₀ : 0 < x₀) (hβ : 1 < β) (hN : 0 ≤ N) :
    ∫ x in (0 : ℝ)..N, stepF x₀ (x₀ ^ β) β x ≤ β / (β - 1) * x₀ := by
  have hβ0 : 0 < β := by linarith
  set f := stepF x₀ (x₀ ^ β) β
  set N' := max N x₀
  have hN' : 0 ≤ N' := le_trans hN (le_max_left _ _)
  have hxN' : x₀ ≤ N' := le_max_right _ _
  have hint : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable f volume a b :=
    fun a b ha hb => stepF_intervalIntegrable hx₀ hβ0 ha hb
  -- extend to `[0, N']`
  have h1 : ∫ x in (0 : ℝ)..N, f x ≤ ∫ x in (0 : ℝ)..N', f x := by
    rw [← integral_add_adjacent_intervals (hint 0 N le_rfl hN) (hint N N' hN hN')]
    have : 0 ≤ ∫ x in N..N', f x :=
      integral_nonneg (le_max_left _ _) fun x hx => stepF_nonneg (by positivity) (hN.trans hx.1)
    linarith
  rw [← integral_add_adjacent_intervals (hint 0 x₀ le_rfl hx₀.le) (hint x₀ N' hx₀.le hN')] at h1
  -- the flat part
  have h2 : ∫ x in (0 : ℝ)..x₀, f x = x₀ := by
    rw [integral_congr (g := fun _ => (1 : ℝ)) (fun x hx => by
      rw [uIcc_of_le hx₀.le, mem_Icc] at hx
      simp only [f, stepF, if_pos hx.2])]
    simp
  -- the tail
  have hgint : IntervalIntegrable (fun x => x₀ ^ β * x ^ (-β)) volume x₀ N' := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    apply ContinuousOn.rpow_const continuousOn_id
    intro x hx
    rw [uIcc_of_le hxN', mem_Icc] at hx
    left; exact (hx₀.trans_le hx.1).ne'
  have h3 : ∫ x in x₀..N', f x ≤ ∫ x in x₀..N', x₀ ^ β * x ^ (-β) := by
    apply integral_mono_on hxN' (hint _ _ hx₀.le hN') hgint
    intro x hx
    simp only [f, stepF]
    split_ifs with h
    · have : x = x₀ := le_antisymm h hx.1
      rw [this, rpow_mul_rpow_neg_self hx₀]
    · exact le_rfl
  have h0 : (0 : ℝ) ∉ [[x₀, N']] := by
    rw [uIcc_of_le hxN', mem_Icc]; intro h; linarith [h.1]
  have h4 : ∫ x in x₀..N', x₀ ^ β * x ^ (-β)
      = x₀ ^ β * ((N' ^ (-β + 1) - x₀ ^ (-β + 1)) / (-β + 1)) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, h0⟩)]
  have h5 : x₀ ^ β * x₀ ^ (-β + 1) = x₀ := by
    rw [← rpow_add hx₀]; simp
  have hNpos : 0 ≤ N' ^ (-β + 1) := rpow_nonneg hN' _
  have h6 : x₀ ^ β * ((N' ^ (-β + 1) - x₀ ^ (-β + 1)) / (-β + 1)) ≤ x₀ / (β - 1) := by
    have hb1 : 0 < β - 1 := by linarith
    have e : x₀ ^ β * ((N' ^ (-β + 1) - x₀ ^ (-β + 1)) / (-β + 1))
        = (x₀ ^ β * x₀ ^ (-β + 1) - x₀ ^ β * N' ^ (-β + 1)) / (β - 1) := by
      have hne : -β + 1 ≠ 0 := by linarith
      generalize N' ^ (-β + 1) = u
      generalize x₀ ^ (-β + 1) = v
      generalize x₀ ^ β = w
      field_simp
      ring
    rw [e, h5]
    apply div_le_div_of_nonneg_right _ hb1.le
    have : 0 ≤ x₀ ^ β * N' ^ (-β + 1) := mul_nonneg (by positivity) hNpos
    linarith
  have h7 : β / (β - 1) * x₀ = x₀ + x₀ / (β - 1) := by
    have hb1 : β - 1 ≠ 0 := by linarith
    field_simp; ring
  rw [h7]
  linarith

/-- `Σ_{i=1}^N min(1, c i^{-β}) ≤ β/(β-1) c^{1/β}`. -/
theorem sum_min_le {c β : ℝ} (hc : 0 < c) (hβ : 1 < β) (N : ℕ) :
    ∑ i ∈ Finset.range N, min 1 (c * ((i : ℝ) + 1) ^ (-β)) ≤ β / (β - 1) * c ^ (1 / β) := by
  have hβ0 : 0 < β := by linarith
  set x₀ := c ^ (1 / β)
  have hx₀ : 0 < x₀ := by positivity
  have hcx : c = x₀ ^ β := by
    rw [← rpow_mul hc.le, one_div_mul_cancel hβ0.ne', rpow_one]
  have hsum := (stepF_antitone hx₀ hβ0).mono (show Icc (0 : ℝ) (0 + N) ⊆ Ici 0 from
    fun x hx => hx.1) |>.sum_le_integral
  rw [zero_add] at hsum
  calc ∑ i ∈ Finset.range N, min 1 (c * ((i : ℝ) + 1) ^ (-β))
      ≤ ∑ i ∈ Finset.range N, stepF x₀ (x₀ ^ β) β (0 + ((i + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [stepF, zero_add]
        push_cast
        split_ifs
        · exact min_le_left _ _
        · rw [← hcx]; exact min_le_right _ _
    _ ≤ _ := hsum
    _ ≤ β / (β - 1) * x₀ := integral_stepF_le hx₀ hβ (by positivity)

/-! ## Capacity condition (Assumption 4 of Corollary E.20) -/

/-- **Effective dimension bound** (proof of Lemma E.21, Assumption 4): if `0 ≤ λ_i ≤ k₂ i^{-β}`
then `d_eff(λ) = Σ_i λ_i/(λ_i + λ) ≤ β/(β-1) k₂^{1/β} λ^{-1/β}` for every `λ > 0`. -/
theorem effective_dim_bound {lam : ℕ → ℝ} {β k₂ : ℝ} (hβ : 1 < β) (hk₂ : 0 < k₂)
    (hlam0 : ∀ i, 0 ≤ lam i) (hlam : ∀ i, lam i ≤ k₂ * ((i : ℝ) + 1) ^ (-β)) {l : ℝ} (hl : 0 < l) :
    ∑' i, lam i / (lam i + l) ≤ β / (β - 1) * k₂ ^ (1 / β) * l ^ (-(1 / β)) := by
  have hβ0 : 0 < β := by linarith
  have hterm : ∀ i, lam i / (lam i + l) ≤ min 1 (k₂ / l * ((i : ℝ) + 1) ^ (-β)) := by
    intro i
    have hpos : 0 < lam i + l := by linarith [hlam0 i]
    apply le_min
    · rw [div_le_one hpos]; linarith
    · calc lam i / (lam i + l) ≤ lam i / l :=
            div_le_div_of_nonneg_left (hlam0 i) hl (by linarith [hlam0 i])
        _ ≤ k₂ * ((i : ℝ) + 1) ^ (-β) / l := div_le_div_of_nonneg_right (hlam i) hl.le
        _ = k₂ / l * ((i : ℝ) + 1) ^ (-β) := by ring
  have hconst : (k₂ / l) ^ (1 / β) = k₂ ^ (1 / β) * l ^ (-(1 / β)) := by
    rw [div_rpow hk₂.le hl.le, rpow_neg hl.le, div_eq_mul_inv]
  have hb : ∀ N, ∑ i ∈ Finset.range N, lam i / (lam i + l)
      ≤ β / (β - 1) * k₂ ^ (1 / β) * l ^ (-(1 / β)) := by
    intro N
    calc _ ≤ ∑ i ∈ Finset.range N, min 1 (k₂ / l * ((i : ℝ) + 1) ^ (-β)) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ ≤ β / (β - 1) * (k₂ / l) ^ (1 / β) := sum_min_le (by positivity) hβ N
      _ = _ := by rw [hconst]; ring
  exact Real.tsum_le_of_sum_range_le (fun i => div_nonneg (hlam0 i) (by linarith [hlam0 i])) hb

/-- `d_eff(λ) ≤ c_γ λ^{-γ}` with `γ = 1/β`, under Definition E.11. -/
theorem capacity_of_decay {lam : ℕ → ℝ} {β k₁ k₂ : ℝ} (h : HasDecayRate lam β k₁ k₂) {l : ℝ}
    (hl : 0 < l) :
    ∑' i, lam i / (lam i + l) ≤ β / (β - 1) * k₂ ^ (1 / β) * l ^ (-(1 / β)) := by
  obtain ⟨hβ, hk₁, hk₂, hb⟩ := h
  exact effective_dim_bound hβ hk₂
    (fun i => le_trans (mul_nonneg hk₁.le (rpow_nonneg (by positivity) _)) (hb i).1)
    (fun i => (hb i).2) hl

/-- With `β = (p+1)/p`: `c_γ = β/(β-1) k₂^{1/β} = (p+1) k₂^{p/(p+1)}` and `γ = 1/β = p/(p+1)`. -/
theorem capacity_const_eq {p k₂ : ℝ} (hp : 0 < p) :
    ((p + 1) / p) / ((p + 1) / p - 1) * k₂ ^ (1 / ((p + 1) / p)) = (p + 1) * k₂ ^ (p / (p + 1))
      ∧ 1 / ((p + 1) / p) = p / (p + 1) := by
  have e1 : 1 / ((p + 1) / p) = p / (p + 1) := by field_simp
  have e2 : ((p + 1) / p) / ((p + 1) / p - 1) = p + 1 := by
    have : (p + 1) / p - 1 = 1 / p := by field_simp; ring
    rw [this]; field_simp
  exact ⟨by rw [e1, e2], e1⟩

/-! ## Moment condition (Assumption 2 of Corollary E.20) -/

/-- If `|y| ≤ B` then `|y|^l ≤ ½ l! B^{l-2} B²` for every `l ≥ 2` (take `J = Q = B`). -/
theorem moment_condition {y B : ℝ} (hy : |y| ≤ B) {l : ℕ} (hl : 2 ≤ l) :
    |y| ^ l ≤ 1 / 2 * (l.factorial : ℝ) * B ^ (l - 2) * B ^ 2 := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) hy
  have h1 : |y| ^ l ≤ B ^ l := pow_le_pow_left₀ (abs_nonneg _) hy l
  have h2 : (2 : ℝ) ≤ l.factorial := by
    have : 2 ≤ l.factorial := by
      calc 2 = (2 : ℕ).factorial := rfl
        _ ≤ l.factorial := Nat.factorial_le hl
    exact_mod_cast this
  have h3 : B ^ (l - 2) * B ^ 2 = B ^ l := by rw [← pow_add, Nat.sub_add_cancel hl]
  calc |y| ^ l ≤ B ^ l := h1
    _ = 1 / 2 * 2 * B ^ l := by ring
    _ ≤ 1 / 2 * (l.factorial : ℝ) * B ^ l := by gcongr
    _ = _ := by rw [mul_assoc _ (B ^ (l - 2)), h3]

/-! ## Lemma E.21 -/

/-- **Exponent bookkeeping in the proof of Lemma E.21**: with `ζ = s/2`, `β = (p+1)/p`,
`γ = 1/β`, one has `1/(2ζ+γ) = (p+1)/(s(p+1)+p)` (so `t_op = λ_op⁻¹ = n^{(p+1)/(s(p+1)+p)}`),
`ζ/(2ζ+γ) = ½ · s(p+1)/(s(p+1)+p)`, and `2ζ + γ > 1 ⇔ s > 1/(p+1)`. -/
theorem E21_exponents {p s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    1 / (2 * (s / 2) + 1 / ((p + 1) / p)) = (p + 1) / (s * (p + 1) + p)
      ∧ (s / 2) / (2 * (s / 2) + 1 / ((p + 1) / p)) = 1 / 2 * (s * (p + 1) / (s * (p + 1) + p))
      ∧ (1 < 2 * (s / 2) + 1 / ((p + 1) / p) ↔ 1 / (p + 1) < s) := by
  have hp1 : 0 < p + 1 := by linarith
  have hγ : 1 / ((p + 1) / p) = p / (p + 1) := by field_simp
  have hden : 2 * (s / 2) + p / (p + 1) = (s * (p + 1) + p) / (p + 1) := by field_simp
  have hD : 0 < s * (p + 1) + p := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hγ, hden]; field_simp
  · rw [hγ, hden]; field_simp
  · rw [hγ, hden, lt_div_iff₀ hp1, div_lt_iff₀ hp1]
    constructor <;> intro h <;> linarith

/-- **Corollary E.20** ([63, Corollary 4.4]), specialized to gradient flow (`a = 0`), for a family
of estimators `err n t ω = ‖f_t - f⋆‖_{L²}` (sample size `n`, stopping time `t`), a kernel `K`
with Mercer eigenvalues `lam`, conditional moments `M l = sup_x E[|y|^l | x]`, and the
coefficients `fc i = ⟨f⋆, e_i⟩` of the target (`f⋆ ∈ cl H`, Lemma E.4, so `f_H = f⋆` and the
`U`-part of Assumption 3 holds with `U = 0`). Its four assumptions are explicit premises:
1. bounded kernel `K ≤ κ²`, `κ ≥ 1`;
2. moment condition `M l ≤ ½ l! J^{l-2} Q²`;
3. source condition `f⋆ = Σ a_i λ_i^ζ e_i`, `Σ a_i² < ∞` (`ζ ∈ [0,1]`);
4. capacity condition `d_eff(λ) = Σ λ_i/(λ_i + λ) ≤ c_γ λ^{-γ}`, `γ ∈ (0,1]`, `2ζ + γ > 1`.
Conclusion: `∃ C`, `P(err n (n^{1/(2ζ+γ)}) ≤ C ln²(6/δ) n^{-ζ/(2ζ+γ)}) ≥ 1 - δ`. Named hypothesis. -/
def HE20 {Ω X : Type*} [MeasurableSpace Ω] (P : Measure Ω) (err : ℕ → ℝ → Ω → ℝ)
    (lam : ℕ → ℝ) (K : X → X → ℝ) (M : ℕ → ℝ) (fc : ℕ → ℝ) : Prop :=
  ∀ κ Q J ζ γ cγ : ℝ, 1 ≤ κ → (∀ x x', K x x' ≤ κ ^ 2) →
    0 < Q → 0 < J → (∀ l : ℕ, 2 ≤ l → M l ≤ 1 / 2 * (l.factorial : ℝ) * J ^ (l - 2) * Q ^ 2) →
    0 ≤ ζ → ζ ≤ 1 → (∃ a : ℕ → ℝ, Summable (fun i => a i ^ 2) ∧ ∀ i, fc i = a i * lam i ^ ζ) →
    0 < γ → γ ≤ 1 → 1 < 2 * ζ + γ →
    (∀ l, 0 < l → ∑' i, lam i / (lam i + l) ≤ cγ * l ^ (-γ)) →
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ δ, 0 < δ → δ < 1 →
      1 - δ ≤ P.real {ω | err n ((n : ℝ) ^ (1 / (2 * ζ + γ))) ω
        ≤ C * log (6 / δ) ^ 2 * (n : ℝ) ^ (-(ζ / (2 * ζ + γ)))}

/-- **Lemma E.21**: under Corollary E.20, the bounded kernel (Lemma E.2: `K^NTK ≤ κ²`), bounded
outputs (`M l ≤ B^l`, Assumption a), the source condition with `ζ = s/2` (Assumption d:
`f⋆ ∈ [H^NTK]^s`) and the eigenvalue decay of Lemma E.12 (rate `β = (p+1)/p`, giving the
capacity condition through `effective_dim_bound`), for `1/(p+1) < s ≤ 2` and
`t_op = n^{(p+1)/(s(p+1)+p)}`: `P(‖f^{NTK}_{t_op} - f⋆‖ ≤ C ln²(6/δ) n^{-½ s(p+1)/(s(p+1)+p)}) ≥ 1 - δ`. -/
theorem lemma_E21 {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω} {err : ℕ → ℝ → Ω → ℝ}
    {lam : ℕ → ℝ} {K : X → X → ℝ} {M : ℕ → ℝ} {fc : ℕ → ℝ} {k₁ k₂ p s κ B : ℝ} (hp : 0 < p)
    (hs1 : 1 / (p + 1) < s) (hs2 : s ≤ 2)
    (hκ : 1 ≤ κ) (hK : ∀ x x', K x x' ≤ κ ^ 2) (hB : 0 < B) (hM : ∀ l : ℕ, 2 ≤ l → M l ≤ B ^ l)
    (hsrc : ∃ a : ℕ → ℝ, Summable (fun i => a i ^ 2) ∧ ∀ i, fc i = a i * lam i ^ (s / 2))
    (hdecay : HasDecayRate lam ((p + 1) / p) k₁ k₂)
    (hE20 : HE20 P err lam K M fc) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ δ, 0 < δ → δ < 1 →
      1 - δ ≤ P.real {ω | err n ((n : ℝ) ^ ((p + 1) / (s * (p + 1) + p))) ω
        ≤ C * log (6 / δ) ^ 2 * (n : ℝ) ^ (-(1 / 2 * (s * (p + 1) / (s * (p + 1) + p))))} := by
  have hmom : ∀ l : ℕ, 2 ≤ l → M l ≤ 1 / 2 * (l.factorial : ℝ) * B ^ (l - 2) * B ^ 2 := by
    intro l hl
    have := moment_condition (y := B) (B := B) (le_of_eq (abs_of_pos hB)) hl
    rw [abs_of_pos hB] at this
    exact (hM l hl).trans this
  have hs : 0 < s := lt_trans (by positivity) hs1
  obtain ⟨e1, e2, e3⟩ := E21_exponents hp hs
  have hγ : 1 / ((p + 1) / p) = p / (p + 1) := by field_simp
  have hγ0 : 0 < 1 / ((p + 1) / p) := by rw [hγ]; positivity
  have hγ1 : 1 / ((p + 1) / p) ≤ 1 := by
    rw [hγ, div_le_one (by linarith)]; linarith
  obtain ⟨C, hC, hbound⟩ := hE20 κ B B (s / 2) (1 / ((p + 1) / p))
    (((p + 1) / p) / ((p + 1) / p - 1) * k₂ ^ (1 / ((p + 1) / p)))
    hκ hK hB hB hmom (by positivity) (by linarith) hsrc hγ0 hγ1 (e3.2 hs1)
    (fun l hl => by
      have := capacity_of_decay hdecay hl
      rwa [mul_assoc] at this ⊢)
  refine ⟨C, hC, fun n hn δ hδ0 hδ1 => ?_⟩
  have := hbound n hn δ hδ0 hδ1
  rwa [e1, e2] at this

end BilevelNTK
