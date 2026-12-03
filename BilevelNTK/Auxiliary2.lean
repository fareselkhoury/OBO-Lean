/-
# Lemmas I.8 and I.10 and Remark C.7: more auxiliary lemmas

Main results
* `lemma_I8`: Lemma I.8 (`x^{-1/a} (ln x)^b ≤ a^b (1 + b)^b n⁻¹` when `x ≥ n^a (ln n)^{ab}`).
* `lemma_I10_i`, `lemma_I10_ii`, `lemma_I10_iii`: Lemma I.10.
* `remark_C7`: Remark C.7.
-/
import BilevelNTK.Auxiliary
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Real Set

noncomputable section

namespace BilevelNTK

/-! ## Lemma I.8 -/

/-- `e ≤ 3`, from `e^{1/8} ≤ 1/(1 - 1/8)`. -/
theorem exp_one_le_three : exp 1 ≤ 3 := by
  have h1 : exp (1 / 8) ≤ 8 / 7 := by
    have := add_one_le_exp (-(1 / 8 : ℝ))
    have hpos := exp_pos (1 / 8 : ℝ)
    have e : exp (1 / 8 : ℝ) * exp (-(1 / 8)) = 1 := by rw [← exp_add]; simp
    nlinarith
  have h2 : exp 1 = exp (1 / 8) ^ 8 := by rw [← exp_nat_mul]; norm_num
  rw [h2]
  calc exp (1 / 8 : ℝ) ^ 8 ≤ (8 / 7) ^ 8 := pow_le_pow_left₀ (exp_pos _).le h1 8
    _ ≤ 3 := by norm_num

/-- **Lemma I.8**: for `n ≥ 3`, `a ≥ 1`, `0 < b ≤ 1` and `x ≥ n^a (ln n)^{ab}`,
`x^{-1/a} (ln x)^b ≤ a^b (1 + b)^b n⁻¹`. -/
theorem lemma_I8 {n a b x : ℝ} (hn : 3 ≤ n) (ha : 1 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hx : n ^ a * log n ^ (a * b) ≤ x) :
    x ^ (-(1 / a)) * log x ^ b ≤ a ^ b * (1 + b) ^ b * n⁻¹ := by
  have hn0 : 0 < n := by linarith
  have hlogn : 1 ≤ log n := by
    rw [← log_exp 1]; exact log_le_log (exp_pos 1) (le_trans exp_one_le_three hn)
  have hlogn0 : 0 < log n := by linarith
  have ha0 : 0 < a := by linarith
  have hc0 : 0 < n ^ a * log n ^ (a * b) := by positivity
  have hx0 : 0 < x := lt_of_lt_of_le hc0 hx
  have hlogc : log (n ^ a * log n ^ (a * b)) = a * log n + a * b * log (log n) := by
    rw [log_mul (by positivity) (by positivity), log_rpow hn0, log_rpow hlogn0]
  have hloglog : 0 ≤ log (log n) := log_nonneg hlogn
  have hy0 : a * b ≤ log (n ^ a * log n ^ (a * b)) := by
    rw [hlogc]
    have : a * b ≤ a * log n := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg ha0.le hb0.le) hloglog]
  have hyc : log (n ^ a * log n ^ (a * b)) ≤ log x := log_le_log hc0 hx
  have hy0pos : 0 < log (n ^ a * log n ^ (a * b)) := lt_of_lt_of_le (by positivity) hy0
  have hypos : 0 < log x := lt_of_lt_of_le hy0pos hyc
  -- `g(y) = -y/a + b ln y` is non-increasing beyond `ab` (tangent line of `ln` at `y0`)
  have hg : ∀ y0 y : ℝ, 0 < y0 → a * b ≤ y0 → y0 ≤ y →
      -(y / a) + b * log y ≤ -(y0 / a) + b * log y0 := by
    intro y0 y hy0pos hy0 hyy
    have hypos : 0 < y := lt_of_lt_of_le hy0pos hyy
    have htan : log y ≤ log y0 + (y - y0) / y0 := by
      have := log_le_sub_one_of_pos (div_pos hypos hy0pos)
      rw [log_div hypos.ne' hy0pos.ne'] at this
      have e : y / y0 - 1 = (y - y0) / y0 := by field_simp
      linarith
    have h1 : b * log y ≤ b * log y0 + b * ((y - y0) / y0) := by
      have := mul_le_mul_of_nonneg_left htan hb0.le; rw [mul_add] at this; exact this
    have h2 : b * ((y - y0) / y0) ≤ (y - y0) / a := by
      rw [mul_div_assoc', div_le_div_iff₀ hy0pos ha0]
      have : 0 ≤ y - y0 := by linarith
      nlinarith
    have : y / a - y0 / a = (y - y0) / a := by ring
    linarith
  have hrep : ∀ z : ℝ, 0 < z → 0 < log z →
      z ^ (-(1 / a)) * log z ^ b = exp (-(log z / a) + b * log (log z)) := by
    intro z hz hlz
    rw [rpow_def_of_pos hz, rpow_def_of_pos hlz, ← exp_add]; congr 1; ring
  have hle : x ^ (-(1 / a)) * log x ^ b
      ≤ (n ^ a * log n ^ (a * b)) ^ (-(1 / a)) * log (n ^ a * log n ^ (a * b)) ^ b := by
    rw [hrep x hx0 hypos, hrep _ hc0 hy0pos]
    exact exp_le_exp.2 (hg _ _ hy0pos hy0 hyc)
  have hca : (n ^ a * log n ^ (a * b)) ^ (-(1 / a)) = n⁻¹ * (log n) ^ (-b) := by
    rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hn0.le, ← rpow_mul hlogn0.le]
    rw [show a * -(1 / a) = -1 by field_simp, show a * b * -(1 / a) = -b by field_simp,
      rpow_neg_one]
  have hlc : log (n ^ a * log n ^ (a * b)) ≤ (1 + b) * (a * log n) := by
    rw [hlogc]
    have : log (log n) ≤ log n - 1 := log_le_sub_one_of_pos hlogn0
    nlinarith [mul_pos ha0 hb0]
  calc x ^ (-(1 / a)) * log x ^ b
      ≤ (n ^ a * log n ^ (a * b)) ^ (-(1 / a)) * log (n ^ a * log n ^ (a * b)) ^ b := hle
    _ ≤ n⁻¹ * (log n) ^ (-b) * ((1 + b) * (a * log n)) ^ b := by
        rw [hca]
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow hy0pos.le hlc hb0.le) (by positivity)
    _ = a ^ b * (1 + b) ^ b * n⁻¹ := by
        rw [mul_rpow (by positivity) (by positivity), mul_rpow ha0.le hlogn0.le, rpow_neg hlogn0.le]
        have : log n ^ b ≠ 0 := (rpow_pos_of_pos hlogn0 b).ne'
        field_simp

/-! ## Lemma I.10 -/

/-- **Lemma I.10 (i)**: for `m ≥ 1`, `δ > 1/2`, `M := max(1-α, δ) < γ` and
`m ≥ 3^{1/(γ - M)}`, `m^{1-α} + m^δ ≤ ⌊m^γ⌋`. -/
theorem lemma_I10_i {m α δ γ : ℝ} (hm : 1 ≤ m) (hδ : 1 / 2 < δ) (hγ : max (1 - α) δ < γ)
    (hm3 : (3 : ℝ) ^ (1 / (γ - max (1 - α) δ)) ≤ m) :
    m ^ (1 - α) + m ^ δ ≤ ⌊m ^ γ⌋ := by
  set M := max (1 - α) δ
  have hm0 : 0 < m := by linarith
  have h1 : m ^ (1 - α) ≤ m ^ M := rpow_le_rpow_of_exponent_le hm (le_max_left _ _)
  have h2 : m ^ δ ≤ m ^ M := rpow_le_rpow_of_exponent_le hm (le_max_right _ _)
  have h3 : 1 ≤ m ^ M := one_le_rpow hm (le_trans (by linarith) (le_max_right _ _))
  have h4 : 3 ≤ m ^ (γ - M) := by
    have hp : 0 < γ - M := by linarith
    have := rpow_le_rpow (by positivity) hm3 hp.le
    rwa [← rpow_mul (by norm_num), one_div_mul_cancel hp.ne', rpow_one] at this
  have h5 : 3 * m ^ M ≤ m ^ γ := by
    have : m ^ γ = m ^ (γ - M) * m ^ M := by rw [← rpow_add hm0]; ring_nf
    rw [this]; nlinarith
  have h6 : m ^ γ - 1 < ⌊m ^ γ⌋ := by
    have := Int.lt_floor_add_one (m ^ γ); linarith
  linarith

/-- **Lemma I.10 (iii)**: for `m ≥ max(36 d²β²/c₀², 1)`, `(3dβ/c₀) ln m ≤ m`. -/
theorem lemma_I10_iii {m d β c₀ : ℝ} (hd : 0 ≤ d) (hβ : 0 ≤ β) (hc : 0 < c₀) (hm1 : 1 ≤ m)
    (hm : 36 * d ^ 2 * β ^ 2 / c₀ ^ 2 ≤ m) : 3 * d * β / c₀ * log m ≤ m := by
  have hm0 : 0 < m := by linarith
  -- `ln m ≤ 2 √m` (Lemma I.6 with α = 1/2)
  have hlog : log m ≤ 2 * sqrt m := by
    have := lemma_I6_1 hm0 (by norm_num : (0 : ℝ) < 1 / 2)
    rw [sqrt_eq_rpow]; linarith [show m ^ (1 / 2 : ℝ) / (1 / 2) = 2 * m ^ (1 / 2 : ℝ) by ring]
  have hs : 6 * d * β / c₀ ≤ sqrt m := by
    have : (6 * d * β / c₀) ^ 2 ≤ m := by
      calc (6 * d * β / c₀) ^ 2 = 36 * d ^ 2 * β ^ 2 / c₀ ^ 2 := by ring
        _ ≤ m := hm
    calc 6 * d * β / c₀ = sqrt ((6 * d * β / c₀) ^ 2) := (sqrt_sq (by positivity)).symm
      _ ≤ sqrt m := sqrt_le_sqrt this
  have hlog0 : 0 ≤ log m := log_nonneg hm1
  calc 3 * d * β / c₀ * log m ≤ 3 * d * β / c₀ * (2 * sqrt m) := by gcongr
    _ = 6 * d * β / c₀ * sqrt m := by ring
    _ ≤ sqrt m * sqrt m := by gcongr
    _ = m := mul_self_sqrt hm0.le

/-- **Lemma I.10 (ii)**: for `0 < α < β ≤ 1`, `B, d > 0` and
`m ≥ max(2^{1/β}, (128 B² d²/(π(β - α)))^{1/(β-α)})`,
`2Bd √(ln m)/⌊m^β⌋ ≤ (√(2π)/4) m^{-α}`. -/
theorem lemma_I10_ii {m α β B d : ℝ} (hα : 0 < α) (hαβ : α < β) (hB : 0 < B)
    (hd : 0 < d) (hm2 : (2 : ℝ) ^ (1 / β) ≤ m)
    (hmB : (128 * B ^ 2 * d ^ 2 / (π * (β - α))) ^ (1 / (β - α)) ≤ m) :
    2 * B * d * sqrt (log m) / ⌊m ^ β⌋ ≤ sqrt (2 * π) / 4 * m ^ (-α) := by
  have hβ : 0 < β := lt_trans hα hαβ
  have hγ : 0 < β - α := by linarith
  have h2 : (1 : ℝ) < 2 ^ (1 / β) := one_lt_rpow (by norm_num) (by positivity)
  have hm1 : 1 < m := lt_of_lt_of_le h2 hm2
  have hm0 : 0 < m := by linarith
  have hπ := pi_pos
  -- `m^β ≥ 2`, hence `⌊m^β⌋ ≥ m^β/2`
  have hmβ : 2 ≤ m ^ β := by
    have := rpow_le_rpow (by positivity) hm2 hβ.le
    rwa [← rpow_mul (by norm_num), one_div_mul_cancel hβ.ne', rpow_one] at this
  have hfl : m ^ β / 2 ≤ ⌊m ^ β⌋ := by
    have := Int.lt_floor_add_one (m ^ β); linarith
  have hfl0 : 0 < (⌊m ^ β⌋ : ℝ) := by linarith
  -- `√(ln m) ≤ m^{(β-α)/2}/√(β-α)` (Lemma I.6)
  have hhalf : (m ^ ((β - α) / 2)) ^ 2 = m ^ (β - α) := by
    rw [← rpow_natCast, ← rpow_mul hm0.le]; congr 1; push_cast; ring
  have hlog : log m ≤ m ^ (β - α) / (β - α) := lemma_I6_1 hm0 hγ
  have hsl : sqrt (log m) ≤ m ^ ((β - α) / 2) / sqrt (β - α) := by
    have e : m ^ ((β - α) / 2) / sqrt (β - α) = sqrt (m ^ (β - α) / (β - α)) := by
      rw [sqrt_div' _ hγ.le, ← hhalf, sqrt_sq (by positivity)]
    rw [e]; exact sqrt_le_sqrt hlog
  -- `16 B d/√(β-α) ≤ √(2π) m^{(β-α)/2}`
  have hmγ : 128 * B ^ 2 * d ^ 2 / (π * (β - α)) ≤ m ^ (β - α) := by
    have := rpow_le_rpow (by positivity) hmB hγ.le
    rwa [← rpow_mul (by positivity), one_div_mul_cancel hγ.ne', rpow_one] at this
  have hkey : 16 * B * d / sqrt (β - α) ≤ sqrt (2 * π) * m ^ ((β - α) / 2) := by
    have hsq : (16 * B * d / sqrt (β - α)) ^ 2 ≤ (sqrt (2 * π) * m ^ ((β - α) / 2)) ^ 2 := by
      rw [div_pow, mul_pow (sqrt (2 * π)), sq_sqrt hγ.le, sq_sqrt (by positivity), hhalf]
      have := mul_le_mul_of_nonneg_left hmγ (by positivity : (0 : ℝ) ≤ 2 * π)
      calc (16 * B * d) ^ 2 / (β - α) = 2 * π * (128 * B ^ 2 * d ^ 2 / (π * (β - α))) := by
            field_simp; ring
        _ ≤ 2 * π * m ^ (β - α) := this
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 hsq
  have hsplit : m ^ (β - α) = m ^ (-α) * m ^ β := by rw [← rpow_add hm0]; ring_nf
  rw [div_le_iff₀ hfl0]
  calc 2 * B * d * sqrt (log m)
      ≤ 2 * B * d * (m ^ ((β - α) / 2) / sqrt (β - α)) := by gcongr
    _ = (16 * B * d / sqrt (β - α)) * m ^ ((β - α) / 2) / 8 := by ring
    _ ≤ sqrt (2 * π) * m ^ ((β - α) / 2) * m ^ ((β - α) / 2) / 8 := by gcongr
    _ = sqrt (2 * π) / 4 * m ^ (-α) * (m ^ β / 2) := by
        rw [mul_assoc (sqrt (2 * π)), ← sq, hhalf, hsplit]; ring
    _ ≤ sqrt (2 * π) / 4 * m ^ (-α) * ⌊m ^ β⌋ := by gcongr

/-! ## Remark C.7 -/

/-- **Remark C.7** (dominant regime). With `η⋆ = (1/(2Gσ))√(ΔF n_g/(L K))`, the second branch of
(22) is active (`η⋆ ≤ 1/(2L)`) as soon as `K ≥ L ΔF n_g/(G²σ²)`, and in that regime the ratio of
the first to the second term of (23) is `(1/(2Gσ))√(LΔF n_g/K) ≤ 1/2`. -/
theorem remark_C7 {L ΔF ng K G σ : ℝ} (hL : 0 < L) (hΔ : 0 < ΔF) (hng : 0 < ng) (hK : 0 < K)
    (hG : 0 < G) (hσ : 0 < σ) (hKbig : L * ΔF * ng / (G ^ 2 * σ ^ 2) ≤ K) :
    1 / (2 * G * σ) * sqrt (ΔF * ng / (L * K)) ≤ 1 / (2 * L) ∧
    (L * ΔF / K) / (2 * G * σ * sqrt (L * ΔF / (K * ng)))
      = 1 / (2 * G * σ) * sqrt (L * ΔF * ng / K) ∧
    1 / (2 * G * σ) * sqrt (L * ΔF * ng / K) ≤ 1 / 2 := by
  have hK' : L * ΔF * ng ≤ K * (G ^ 2 * σ ^ 2) := by
    rwa [div_le_iff₀ (by positivity)] at hKbig
  refine ⟨?_, ?_, ?_⟩
  · -- `√(ΔF n_g/(LK)) ≤ Gσ/L`
    have h : sqrt (ΔF * ng / (L * K)) ≤ G * σ / L := by
      rw [show G * σ / L = sqrt ((G * σ / L) ^ 2) from (sqrt_sq (by positivity)).symm]
      apply sqrt_le_sqrt
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hK', mul_pos hL hL]
    calc 1 / (2 * G * σ) * sqrt (ΔF * ng / (L * K)) ≤ 1 / (2 * G * σ) * (G * σ / L) := by gcongr
      _ = 1 / (2 * L) := by field_simp
  · have e : sqrt (L * ΔF * ng / K) * sqrt (L * ΔF / (K * ng)) = L * ΔF / K := by
      rw [← sqrt_mul (by positivity)]
      rw [show L * ΔF * ng / K * (L * ΔF / (K * ng)) = (L * ΔF / K) ^ 2 by field_simp]
      exact sqrt_sq (by positivity)
    have hs : 0 < sqrt (L * ΔF / (K * ng)) := sqrt_pos.2 (by positivity)
    rw [← e]; field_simp
  · have h : sqrt (L * ΔF * ng / K) ≤ G * σ := by
      rw [show G * σ = sqrt ((G * σ) ^ 2) from (sqrt_sq (by positivity)).symm]
      apply sqrt_le_sqrt
      rw [div_le_iff₀ hK]; nlinarith
    calc 1 / (2 * G * σ) * sqrt (L * ΔF * ng / K) ≤ 1 / (2 * G * σ) * (G * σ) := by gcongr
      _ = 1 / 2 := by field_simp

end BilevelNTK
