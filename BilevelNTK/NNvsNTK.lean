/-
# Lemmas E.13 and E.19: finite-width versus infinite-width dynamics

The finite-width kernel (34) on the training inputs is any time-dependent matrix within `Δ` of the
NTK Gram matrix entrywise. `vnorm` is the Euclidean norm `√(v ⬝ᵥ v)`. The paper proves the first
result with Duhamel's formula and Grönwall's inequality; we use an equivalent barrier
(comparison) argument on `‖e(t)‖²`.

Main results
* `lemma_E13_NN`: Lemma E.13 (second bound), `‖r^NN(t) - r^NTK(t)‖ ≤ Δ t e^{(Δ - λ₀/n)t} √n B`.
* `lemma_E19_core`: the deterministic estimate (56) behind Lemma E.19.
* `lemma_E19_simplified`: the simplification (57) when `Δ ≤ min(1, λ₀/(2n))`.
* `lemma_E19_final`: the final form of Lemma E.19 in terms of the width `m`.
-/
import BilevelNTK.NTK

open scoped Matrix
open Matrix Set Filter

noncomputable section

namespace BilevelNTK

variable {n : ℕ}

/-- `‖M r‖² ≤ (nΔ)² ‖r‖²` when all entries of `M` are bounded by `Δ`. -/
theorem nsq_mulVec_le {M : Matrix (Fin n) (Fin n) ℝ} {Δ : ℝ} (hM : ∀ i j, |M i j| ≤ Δ)
    (r : Fin n → ℝ) : nsq (M *ᵥ r) ≤ (n * Δ) ^ 2 * nsq r := by
  have hrow : ∀ i, (M *ᵥ r) i ^ 2 ≤ (n * Δ ^ 2) * nsq r := by
    intro i
    have h1 := dot_sq_le (fun j => M i j) r
    have h2 : nsq (fun j => M i j) ≤ n * Δ ^ 2 := by
      rw [nsq_eq_sum]
      calc ∑ j, M i j ^ 2 ≤ ∑ _j : Fin n, Δ ^ 2 := Finset.sum_le_sum fun j _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM i j) 2
        _ = n * Δ ^ 2 := by simp
    have : (M *ᵥ r) i = (fun j => M i j) ⬝ᵥ r := rfl
    rw [this]
    calc _ ≤ nsq (fun j => M i j) * nsq r := h1
      _ ≤ n * Δ ^ 2 * nsq r := mul_le_mul_of_nonneg_right h2 (nsq_nonneg r)
  rw [nsq_eq_sum]
  calc ∑ i, (M *ᵥ r) i ^ 2 ≤ ∑ _i : Fin n, n * Δ ^ 2 * nsq r := Finset.sum_le_sum fun i _ => hrow i
    _ = (n * Δ) ^ 2 * nsq r := by simp; ring

/-- Euclidean norm of a vector. -/
def vnorm (v : Fin n → ℝ) : ℝ := Real.sqrt (nsq v)

theorem vnorm_nonneg (v : Fin n → ℝ) : 0 ≤ vnorm v := Real.sqrt_nonneg _

theorem vnorm_sq (v : Fin n → ℝ) : vnorm v ^ 2 = nsq v := Real.sq_sqrt (nsq_nonneg v)

theorem dot_le_vnorm (v w : Fin n → ℝ) : v ⬝ᵥ w ≤ vnorm v * vnorm w := dot_le v w

theorem vnorm_neg (v : Fin n → ℝ) : vnorm (-v) = vnorm v := by
  unfold vnorm nsq; rw [neg_dotProduct, dotProduct_neg, neg_neg]

theorem vnorm_add_le (v w : Fin n → ℝ) : vnorm (v + w) ≤ vnorm v + vnorm w := by
  have h : nsq (v + w) ≤ (vnorm v + vnorm w) ^ 2 := by
    have e : nsq (v + w) = nsq v + 2 * (v ⬝ᵥ w) + nsq w := by
      unfold nsq; simp only [add_dotProduct, dotProduct_add, dotProduct_comm w v]; ring
    rw [e, add_sq, vnorm_sq, vnorm_sq]
    linarith [dot_le_vnorm v w]
  calc vnorm (v + w) ≤ Real.sqrt ((vnorm v + vnorm w) ^ 2) := Real.sqrt_le_sqrt h
    _ = vnorm v + vnorm w := Real.sqrt_sq (add_nonneg (vnorm_nonneg _) (vnorm_nonneg _))

theorem vnorm_mulVec_le {M : Matrix (Fin n) (Fin n) ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hM : ∀ i j, |M i j| ≤ Δ) (r : Fin n → ℝ) : vnorm (M *ᵥ r) ≤ n * Δ * vnorm r := by
  have := nsq_mulVec_le hM r
  calc vnorm (M *ᵥ r) ≤ Real.sqrt ((n * Δ * vnorm r) ^ 2) := by
        apply Real.sqrt_le_sqrt; rw [mul_pow, vnorm_sq]; exact this
    _ = n * Δ * vnorm r := Real.sqrt_sq (by have := vnorm_nonneg r; positivity)

/-- **Lemma E.13 (second bound).** Let `A = K/n` be `μ`-coercive (`μ = λ₀/n`) and let the
finite-width kernel matrix `K_t` satisfy `|K_t - K|_{ij} ≤ Δ`. If `r^NN' = -(K_t/n) r^NN`,
`r^NTK' = -(K/n) r^NTK` and `r^NN(0) = r^NTK(0) = -Y` with `‖Y‖ ≤ √n B`, then for `t ≥ 0`,
`‖r^NN(t) - r^NTK(t)‖ ≤ Δ t e^{(Δ - μ)t} √n B`. -/
theorem lemma_E13_NN (hn : 0 < n) {K : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    (hA : Coercive ((1 / (n : ℝ)) • K) μ) {Kt : ℝ → Matrix (Fin n) (Fin n) ℝ} {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hKt : ∀ s i j, |Kt s i j - K i j| ≤ Δ) {rNN rNTK : ℝ → Fin n → ℝ}
    (hNN : ∀ s, HasDerivAt rNN (-(((1 / (n : ℝ)) • Kt s) *ᵥ rNN s)) s)
    (hNTK : ∀ s, HasDerivAt rNTK (-(((1 / (n : ℝ)) • K) *ᵥ rNTK s)) s)
    (h0 : rNN 0 = rNTK 0) {c : ℝ} (hc : vnorm (rNTK 0) ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    vnorm (rNN t - rNTK t) ≤ Δ * t * Real.exp ((Δ - μ) * t) * c := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hc0 : 0 ≤ c := le_trans (vnorm_nonneg _) hc
  set A := (1 / (n : ℝ)) • K
  set γ := Δ - μ
  set e : ℝ → Fin n → ℝ := fun s => rNN s - rNTK s
  -- the NTK residual decays: `‖r^NTK(s)‖ ≤ e^{-μ s} c`
  have hdecay : ∀ s, 0 ≤ s → vnorm (rNTK s) ≤ Real.exp (-(μ * s)) * c := by
    intro s hs
    have h := nsq_le_of_hasDerivAt hA hNTK hs
    have hc2 : nsq (rNTK 0) ≤ c ^ 2 := by
      rw [← vnorm_sq]; exact pow_le_pow_left₀ (vnorm_nonneg _) hc 2
    have : nsq (rNTK s) ≤ (Real.exp (-(μ * s)) * c) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      calc nsq (rNTK s) ≤ Real.exp (-(2 * μ * s)) * nsq (rNTK 0) := h
        _ ≤ Real.exp (-(2 * μ * s)) * c ^ 2 := by gcongr
        _ = _ := by congr 2; push_cast; ring
    calc vnorm (rNTK s) ≤ Real.sqrt ((Real.exp (-(μ * s)) * c) ^ 2) := Real.sqrt_le_sqrt this
      _ = _ := Real.sqrt_sq (by positivity)
  -- derivative of `e` and of `u = ‖e‖²`
  have he : ∀ s, HasDerivAt e (-(A *ᵥ e s) - ((1 / (n : ℝ)) • (Kt s - K)) *ᵥ rNN s) s := by
    intro s
    have := (hNN s).sub (hNTK s)
    convert this using 1
    simp only [e]
    rw [Matrix.mulVec_sub, smul_sub, Matrix.sub_mulVec]
    abel
  set u : ℝ → ℝ := fun s => nsq (e s)
  have hu : ∀ s, HasDerivAt u (2 * (e s ⬝ᵥ (-(A *ᵥ e s) - ((1 / (n : ℝ)) • (Kt s - K)) *ᵥ rNN s)))
      s := fun s => hasDerivAt_nsq (he s)
  -- differential inequality `u' ≤ 2γ u + 2Δ ‖e‖ ‖r^NTK‖`
  have hineq : ∀ s, 2 * (e s ⬝ᵥ (-(A *ᵥ e s) - ((1 / (n : ℝ)) • (Kt s - K)) *ᵥ rNN s))
      ≤ 2 * γ * u s + 2 * Δ * vnorm (e s) * vnorm (rNTK s) := by
    intro s
    have h1 := hA (e s)
    have hM : ∀ i j, |((1 / (n : ℝ)) • (Kt s - K)) i j| ≤ Δ / n := by
      intro i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / n), one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hKt s i j) hnr.le
    have h2 := vnorm_mulVec_le (by positivity) hM (rNN s)
    rw [show (n : ℝ) * (Δ / n) = Δ by field_simp] at h2
    have h3 := dot_le_vnorm (e s) (((1 / (n : ℝ)) • (Kt s - K)) *ᵥ rNN s)
    have h4 : vnorm (rNN s) ≤ vnorm (e s) + vnorm (rNTK s) := by
      have := vnorm_add_le (e s) (rNTK s)
      simpa [e] using this
    have h5 : -(e s ⬝ᵥ (((1 / (n : ℝ)) • (Kt s - K)) *ᵥ rNN s)) ≤ vnorm (e s) * (Δ * vnorm (rNN s)) := by
      have h6 := dot_le_vnorm (e s) (-(((1 / (n : ℝ)) • (Kt s - K)) *ᵥ rNN s))
      have h7 : vnorm (-(((1 / (n : ℝ)) • (Kt s - K)) *ᵥ rNN s))
          = vnorm (((1 / (n : ℝ)) • (Kt s - K)) *ᵥ rNN s) := by simp [vnorm, nsq]
      rw [dotProduct_neg, h7] at h6
      exact h6.trans (mul_le_mul_of_nonneg_left h2 (vnorm_nonneg _))
    have hu2 : u s = vnorm (e s) ^ 2 := (vnorm_sq _).symm
    rw [dotProduct_sub, dotProduct_neg, hu2]
    have hve := vnorm_nonneg (e s)
    have := mul_le_mul_of_nonneg_left h4 (mul_nonneg hΔ hve)
    simp only [u, γ] at *
    rw [← vnorm_sq] at h1
    nlinarith
  -- barrier `s_ε(x) = Δ c x e^{γx} + ε e^{(γ+1)x}`
  have key : ∀ ε > 0, vnorm (e t) ≤ Δ * c * t * Real.exp (γ * t) + ε * Real.exp ((γ + 1) * t) := by
    intro ε hε
    set sε : ℝ → ℝ := fun x => Δ * c * x * Real.exp (γ * x) + ε * Real.exp ((γ + 1) * x)
    set sε' : ℝ → ℝ := fun x => γ * sε x + Δ * c * Real.exp (γ * x) + ε * Real.exp ((γ + 1) * x)
    have hs : ∀ x, HasDerivAt sε (sε' x) x := by
      intro x
      have h1 : HasDerivAt (fun x => Real.exp (γ * x)) (Real.exp (γ * x) * γ) x := by
        simpa using ((hasDerivAt_id x).const_mul γ).exp
      have h2 : HasDerivAt (fun x => Real.exp ((γ + 1) * x)) (Real.exp ((γ + 1) * x) * (γ + 1)) x := by
        simpa using ((hasDerivAt_id x).const_mul (γ + 1)).exp
      have h3 := (((hasDerivAt_id x).const_mul (Δ * c)).mul h1).add (h2.const_mul ε)
      convert h3 using 1
      simp only [sε', sε, id]; ring
    have hspos : ∀ x, 0 ≤ x → 0 < sε x := fun x hx => by
      have : 0 ≤ Δ * c * x * Real.exp (γ * x) := by positivity
      have : 0 < ε * Real.exp ((γ + 1) * x) := by positivity
      simp only [sε]; linarith
    have hB : ∀ x, HasDerivAt (fun x => sε x ^ 2) (2 * sε x * sε' x) x := by
      intro x
      have := (hs x).pow 2
      convert this using 1; simp
    have hcmp := image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := t) (f := u)
      (f' := fun s => 2 * (e s ⬝ᵥ (-(A *ᵥ e s) - ((1 / (n : ℝ)) • (Kt s - K)) *ᵥ rNN s)))
      (fun x _ => (hu x).continuousAt.continuousWithinAt) (fun x _ => (hu x).hasDerivWithinAt)
      (B := fun x => sε x ^ 2) (B' := fun x => 2 * sε x * sε' x)
      (by
        have : u 0 = 0 := by simp [u, e, h0, nsq]
        rw [this]; positivity)
      hB
      (by
        intro x hx hux
        have hx0 := hx.1
        have hsx := hspos x hx0
        have hvn : vnorm (e x) = sε x := by
          rw [vnorm, show nsq (e x) = u x from rfl, hux, Real.sqrt_sq hsx.le]
        have hd := hineq x
        have hdec := hdecay x hx0
        have hexp : Real.exp (-(μ * x)) ≤ Real.exp (γ * x) := by
          apply Real.exp_le_exp.2; simp only [γ]; nlinarith
        have hpos : 0 < sε x * (ε * Real.exp ((γ + 1) * x)) := by positivity
        have hux' : u x = sε x ^ 2 := hux
        calc _ ≤ 2 * γ * u x + 2 * Δ * vnorm (e x) * vnorm (rNTK x) := hd
          _ ≤ 2 * γ * sε x ^ 2 + 2 * Δ * sε x * (Real.exp (-(μ * x)) * c) := by
              rw [hux', hvn]; gcongr
          _ ≤ 2 * γ * sε x ^ 2 + 2 * Δ * sε x * (Real.exp (γ * x) * c) := by gcongr
          _ < 2 * sε x * sε' x := by simp only [sε']; nlinarith)
    have hut := hcmp ⟨ht, le_rfl⟩
    have hst := hspos t ht
    calc vnorm (e t) = Real.sqrt (u t) := rfl
      _ ≤ Real.sqrt (sε t ^ 2) := Real.sqrt_le_sqrt hut
      _ = sε t := Real.sqrt_sq hst.le
  -- let `ε → 0`
  have : vnorm (e t) ≤ Δ * c * t * Real.exp (γ * t) := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    have hE := Real.exp_pos ((γ + 1) * t)
    have := key (δ / Real.exp ((γ + 1) * t)) (by positivity)
    rwa [div_mul_cancel₀ _ hE.ne'] at this
  calc vnorm (rNN t - rNTK t) = vnorm (e t) := rfl
    _ ≤ Δ * c * t * Real.exp (γ * t) := this
    _ = Δ * t * Real.exp ((Δ - μ) * t) * c := by simp only [γ]; ring

/-- **Lemma E.19, deterministic core (Equation (56)).** Fix an input `x`. Let
`f^NN_s(x)' = -(1/n) K^m_s(x, X) · r^NN(s)` and `f^NTK_s(x)' = -(1/n) K(x, X) · r^NTK(s)`, both
starting at `0` (mirrored initialization). Assume `|K^m_s(x, x_i) - K(x, x_i)| ≤ Δ`,
`|K(x, x_i)| ≤ κ`, the NTK residual decays as `‖r^NTK(s)‖ ≤ e^{-μs} √n B` and
`‖r^NN(s) - r^NTK(s)‖ ≤ Δ s e^{γs} √n B` (Lemma E.13), with `γ ≠ 0`, `μ > 0`. Then
`|f^NN_t(x) - f^NTK_t(x)| ≤ Δ B (Δ + κ) (e^{γt}(γt - 1)/γ² + 1/γ²) + Δ B (1 - e^{-μt})/μ`. -/
theorem lemma_E19_core (hn : 0 < n) {fNN fNTK : ℝ → ℝ} {kNN : ℝ → Fin n → ℝ}
    {k : Fin n → ℝ} {rNN rNTK : ℝ → Fin n → ℝ} {Δ κ c μ γ : ℝ} (hΔ : 0 ≤ Δ) (hκ0 : 0 ≤ κ)
    (_hc : 0 ≤ c) (hμ : 0 < μ) (hγ : γ ≠ 0)
    (hfNN : ∀ s, HasDerivAt fNN (-(1 / (n : ℝ)) * (kNN s ⬝ᵥ rNN s)) s)
    (hfNTK : ∀ s, HasDerivAt fNTK (-(1 / (n : ℝ)) * (k ⬝ᵥ rNTK s)) s)
    (h0 : fNN 0 = 0) (h0' : fNTK 0 = 0) (hkΔ : ∀ s i, |kNN s i - k i| ≤ Δ) (hkκ : ∀ i, |k i| ≤ κ)
    (hr : ∀ s, 0 ≤ s → vnorm (rNTK s) ≤ Real.exp (-(μ * s)) * (Real.sqrt n * c))
    (he : ∀ s, 0 ≤ s → vnorm (rNN s - rNTK s) ≤ Δ * s * Real.exp (γ * s) * (Real.sqrt n * c))
    {t : ℝ} (ht : 0 ≤ t) :
    |fNN t - fNTK t| ≤ Δ * c * (Δ + κ) * (Real.exp (γ * t) * (γ * t - 1) / γ ^ 2 + 1 / γ ^ 2)
      + Δ * c * (1 - Real.exp (-(μ * t))) / μ := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnr.le
  -- row-vector bounds
  have hrow : ∀ (v : Fin n → ℝ) (C : ℝ), 0 ≤ C → (∀ i, |v i| ≤ C) → vnorm v ≤ Real.sqrt n * C := by
    intro v C hC hv
    have : nsq v ≤ n * C ^ 2 := by
      rw [nsq_eq_sum]
      calc ∑ i, v i ^ 2 ≤ ∑ _i : Fin n, C ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
        _ = n * C ^ 2 := by simp
    calc vnorm v ≤ Real.sqrt (n * C ^ 2) := Real.sqrt_le_sqrt this
      _ = Real.sqrt n * C := by rw [Real.sqrt_mul hnr.le, Real.sqrt_sq hC]
  set G : ℝ → ℝ := fun t => Δ * c * (Δ + κ) * (Real.exp (γ * t) * (γ * t - 1) / γ ^ 2 + 1 / γ ^ 2)
      + Δ * c * (1 - Real.exp (-(μ * t))) / μ
  set G' : ℝ → ℝ := fun t => Δ * c * (Δ + κ) * (t * Real.exp (γ * t)) + Δ * c * Real.exp (-(μ * t))
  have hG : ∀ t, HasDerivAt G (G' t) t := by
    intro t
    have h1 : HasDerivAt (fun t => Real.exp (γ * t)) (Real.exp (γ * t) * γ) t := by
      simpa using ((hasDerivAt_id t).const_mul γ).exp
    have h2 : HasDerivAt (fun t => Real.exp (-(μ * t))) (Real.exp (-(μ * t)) * (-μ)) t := by
      simpa using ((hasDerivAt_id t).const_mul μ).neg.exp
    have h3 : HasDerivAt (fun t => γ * t - 1) γ t := by
      simpa using ((hasDerivAt_id t).const_mul γ).sub_const 1
    have h4 := ((((h1.mul h3).div_const (γ ^ 2)).add_const (1 / γ ^ 2)).const_mul (Δ * c * (Δ + κ))).add
      (((h2.const_sub 1).const_mul (Δ * c)).div_const μ)
    convert h4 using 1
    simp only [G']
    field_simp
    ring
  have hD : ∀ s, HasDerivAt (fun s => fNN s - fNTK s)
      (-(1 / (n : ℝ)) * (kNN s ⬝ᵥ rNN s) - -(1 / (n : ℝ)) * (k ⬝ᵥ rNTK s)) s :=
    fun s => (hfNN s).sub (hfNTK s)
  have hbound : ∀ s ∈ Ico (0 : ℝ) t,
      ‖-(1 / (n : ℝ)) * (kNN s ⬝ᵥ rNN s) - -(1 / (n : ℝ)) * (k ⬝ᵥ rNTK s)‖ ≤ G' s := by
    intro s hs
    have hs0 := hs.1
    have e : -(1 / (n : ℝ)) * (kNN s ⬝ᵥ rNN s) - -(1 / (n : ℝ)) * (k ⬝ᵥ rNTK s)
        = -(1 / (n : ℝ)) * (kNN s ⬝ᵥ (rNN s - rNTK s) + (kNN s - k) ⬝ᵥ rNTK s) := by
      simp only [dotProduct_sub, sub_dotProduct]; ring
    rw [e, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / n)]
    have hk1 : vnorm (kNN s - k) ≤ Real.sqrt n * Δ :=
      hrow _ _ hΔ fun i => by simpa using hkΔ s i
    have hk2 : vnorm k ≤ Real.sqrt n * κ := hrow _ _ hκ0 hkκ
    have hk3 : vnorm (kNN s) ≤ Real.sqrt n * (Δ + κ) := by
      have := vnorm_add_le (kNN s - k) k
      simp only [sub_add_cancel] at this
      linarith
    have hd1 : |kNN s ⬝ᵥ (rNN s - rNTK s)| ≤ vnorm (kNN s) * vnorm (rNN s - rNTK s) := by
      rw [abs_le]; constructor
      · have := dot_le_vnorm (-kNN s) (rNN s - rNTK s)
        have h7 : vnorm (-kNN s) = vnorm (kNN s) := vnorm_neg _
        rw [neg_dotProduct, h7] at this; linarith
      · exact dot_le_vnorm _ _
    have hd2 : |(kNN s - k) ⬝ᵥ rNTK s| ≤ vnorm (kNN s - k) * vnorm (rNTK s) := by
      rw [abs_le]; constructor
      · have := dot_le_vnorm (-(kNN s - k)) (rNTK s)
        have h7 : vnorm (-(kNN s - k)) = vnorm (kNN s - k) := vnorm_neg _
        rw [neg_dotProduct, h7] at this; linarith
      · exact dot_le_vnorm _ _
    have hE1 := he s hs0
    have hE2 := hr s hs0
    have hv1 := vnorm_nonneg (rNN s - rNTK s)
    have hv2 := vnorm_nonneg (rNTK s)
    calc 1 / (n : ℝ) * |kNN s ⬝ᵥ (rNN s - rNTK s) + (kNN s - k) ⬝ᵥ rNTK s|
        ≤ 1 / n * (vnorm (kNN s) * vnorm (rNN s - rNTK s) + vnorm (kNN s - k) * vnorm (rNTK s)) := by
          gcongr
          exact (abs_add_le _ _).trans (add_le_add hd1 hd2)
      _ ≤ 1 / n * ((Real.sqrt n * (Δ + κ)) * (Δ * s * Real.exp (γ * s) * (Real.sqrt n * c))
          + (Real.sqrt n * Δ) * (Real.exp (-(μ * s)) * (Real.sqrt n * c))) := by
          gcongr
      _ = 1 / n * (Real.sqrt n * Real.sqrt n) * (Δ * c * (Δ + κ) * (s * Real.exp (γ * s))
          + Δ * c * Real.exp (-(μ * s))) := by ring
      _ = G' s := by
          rw [hsqrt, one_div, inv_mul_cancel₀ hnr.ne', one_mul]
  have hG0 : G 0 = 0 := by
    simp only [G, mul_zero, Real.exp_zero, neg_zero, sub_self, zero_sub, one_mul, zero_div,
      add_zero]
    ring
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t)
    (f := fun s => fNN s - fNTK s)
    (fun x _ => (hD x).continuousAt.continuousWithinAt) (fun x _ => (hD x).hasDerivWithinAt)
    (B := G) (by rw [hG0]; simp [h0, h0']) hG hbound ⟨ht, le_rfl⟩
  rw [Real.norm_eq_abs] at this
  exact this

/-- **Equation (57)**: if moreover `Δ ≤ 1` and `γ = Δ - λ₀/n ≤ -λ₀/(2n)` (both guaranteed for
large width by Lemma I.9), then with `μ = λ₀/n`,
`|f^NN_t(x) - f^NTK_t(x)| ≤ Δ c ((1 + κ) 4n²/λ₀² + n/λ₀)`. -/
theorem lemma_E19_simplified {Δ κ c lam0 γ t : ℝ} {n : ℝ} (hn : 0 < n) (hΔ : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hκ0 : 0 ≤ κ) (hc : 0 ≤ c) (hlam0 : 0 < lam0) (hγ : γ ≤ -(lam0 / n) / 2) (ht : 0 ≤ t) :
    Δ * c * (Δ + κ) * (Real.exp (γ * t) * (γ * t - 1) / γ ^ 2 + 1 / γ ^ 2)
      + Δ * c * (1 - Real.exp (-(lam0 / n * t))) / (lam0 / n)
      ≤ Δ * c * ((1 + κ) * (4 * n ^ 2 / lam0 ^ 2) + n / lam0) := by
  have hμ : 0 < lam0 / n := by positivity
  have hγneg : γ < 0 := by linarith
  have hγ2 : 0 < γ ^ 2 := by nlinarith
  have h1 : Real.exp (γ * t) * (γ * t - 1) / γ ^ 2 ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ hγ2.le
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    nlinarith
  have h2 : 1 / γ ^ 2 ≤ 4 * n ^ 2 / lam0 ^ 2 := by
    have : (lam0 / n / 2) ^ 2 ≤ γ ^ 2 := by nlinarith
    rw [div_le_div_iff₀ hγ2 (by positivity)]
    have e : (lam0 / n / 2) ^ 2 * (4 * n ^ 2) = lam0 ^ 2 := by field_simp; ring
    nlinarith
  have h3 : (1 - Real.exp (-(lam0 / n * t))) / (lam0 / n) ≤ n / lam0 := by
    rw [div_le_iff₀ hμ]
    have : 0 < Real.exp (-(lam0 / n * t)) := Real.exp_pos _
    have : n / lam0 * (lam0 / n) = 1 := by field_simp
    nlinarith
  have hΔκ : Δ + κ ≤ 1 + κ := by linarith
  have hA : Real.exp (γ * t) * (γ * t - 1) / γ ^ 2 + 1 / γ ^ 2 ≤ 4 * n ^ 2 / lam0 ^ 2 := by linarith
  have hA0 : 0 ≤ Real.exp (γ * t) * (γ * t - 1) / γ ^ 2 + 1 / γ ^ 2 := by
    have : Real.exp (γ * t) * (γ * t - 1) + 1 ≥ 0 := by
      -- `e^{x}(x - 1) + 1 ≥ 0` for all `x` (convexity of `x ↦ e^x` at `x`, evaluated at `0`)
      have := Real.add_one_le_exp (-(γ * t))
      have he := Real.exp_pos (γ * t)
      have : Real.exp (γ * t) * Real.exp (-(γ * t)) = 1 := by rw [← Real.exp_add]; simp
      nlinarith
    rw [← add_div]; exact div_nonneg (by linarith) hγ2.le
  have hΔc : 0 ≤ Δ * c := mul_nonneg hΔ hc
  calc _ ≤ Δ * c * (1 + κ) * (4 * n ^ 2 / lam0 ^ 2) + Δ * c * (n / lam0) := by
        have e1 : Δ * c * (Δ + κ) * (Real.exp (γ * t) * (γ * t - 1) / γ ^ 2 + 1 / γ ^ 2)
            ≤ Δ * c * (1 + κ) * (4 * n ^ 2 / lam0 ^ 2) := by
          have := mul_le_mul hΔκ hA hA0 (by linarith)
          nlinarith [mul_le_mul_of_nonneg_left this hΔc]
        have e2 : Δ * c * (1 - Real.exp (-(lam0 / n * t))) / (lam0 / n) ≤ Δ * c * (n / lam0) := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h3 hΔc
        linarith
    _ = _ := by ring

/-- **Lemma E.19 (final step).** On the event where `Δ ≤ C m^{-1/12} √(ln m)`, the bound (57)
gives `|f^NN - f^NTK| ≤ C m^{-1/12} √(ln m) · P₂` with `P₂ = B n² (4(1+κ)λ₀⁻² + λ₀⁻¹)`
(here `c = √n B` and `n ≤ n²`); if moreover `m ≥ P₂²⁴` this is `≤ C m^{-1/24} √(ln m)`. -/
theorem lemma_E19_final {C m P₂ : ℝ} (hC : 0 ≤ C) (hm : 1 ≤ m) (hP : 0 ≤ P₂)
    (hmP : P₂ ^ (24 : ℝ) ≤ m) :
    C * m ^ (-(1 / 12 : ℝ)) * Real.sqrt (Real.log m) * P₂
      ≤ C * m ^ (-(1 / 24 : ℝ)) * Real.sqrt (Real.log m) := by
  have hm0 : 0 < m := by linarith
  have hP24 : P₂ ≤ m ^ (1 / 24 : ℝ) := by
    have := Real.rpow_le_rpow (by positivity) hmP (by norm_num : (0 : ℝ) ≤ 1 / 24)
    rwa [← Real.rpow_mul hP, show (24 : ℝ) * (1 / 24) = 1 by norm_num, Real.rpow_one] at this
  have hsplit : m ^ (-(1 / 12 : ℝ)) * m ^ (1 / 24 : ℝ) = m ^ (-(1 / 24 : ℝ)) := by
    rw [← Real.rpow_add hm0]; norm_num
  have h0 : 0 ≤ C * m ^ (-(1 / 12 : ℝ)) * Real.sqrt (Real.log m) := by positivity
  calc C * m ^ (-(1 / 12 : ℝ)) * Real.sqrt (Real.log m) * P₂
      ≤ C * m ^ (-(1 / 12 : ℝ)) * Real.sqrt (Real.log m) * m ^ (1 / 24 : ℝ) :=
        mul_le_mul_of_nonneg_left hP24 h0
    _ = C * m ^ (-(1 / 24 : ℝ)) * Real.sqrt (Real.log m) := by rw [← hsplit]; ring

end BilevelNTK
