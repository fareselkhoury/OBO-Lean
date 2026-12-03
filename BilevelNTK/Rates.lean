/-
# Proposition D.6 and Corollary 3.2: from generalization rates to the sample complexity

* `expectation_split`: the good-event decomposition used in (27) and in Proposition E.25. If
  `X ≤ a` on `F`, `X ≤ b` everywhere and `P(Fᶜ) ≤ δ`, then `E X ≤ a + bδ`.
* `net_extension`: the `ε`-net step of Proposition D.4 (a bound on a net plus `L`-Lipschitz
  continuity gives the bound everywhere, up to `Lε`).

Main results
* `prop_D6_pointwise`, `prop_D6`: Proposition D.6,
  `E sup_ω ‖â_ω - a⋆_ω‖² ≤ 2(E sup_ω ‖ĥ_ω - h⋆_ω‖² + E‖b̂ - b⋆‖²)`.
* `corollary_3_2`: Corollary 3.2 (the rates `e_h`, `e_b` plugged into Theorem 2.4). The explicit
  rates of Proposition 3.1 are supplied by `corollary_3_2_rates` in `EndToEnd.lean`.
-/
import BilevelNTK.SGD
import BilevelNTK.Estimator

open scoped RealInnerProductSpace
open Set MeasureTheory Filter

noncomputable section

namespace BilevelNTK

/-! ### Proposition D.6 -/

/-- **Proposition D.6** (pointwise in the data). For every realization of the data, every `ω`
and every `x`, `(â_ω - a⋆_ω)² ≤ 2(ĥ_ω - h⋆_ω)² + 2(b̂ - b⋆)²`; integrating against `P_X`,
taking `sup_ω` and then the expectation gives the proposition. -/
theorem prop_D6_pointwise (hhat bhat hst bst : ℝ) :
    ((-hhat + bhat) - (-hst + bst)) ^ 2 ≤ 2 * ((hhat - hst) ^ 2 + (bhat - bst) ^ 2) := by
  nlinarith [sq_nonneg ((hhat - hst) + (bhat - bst))]

/-- **Proposition D.6** (integrated form): if `Ξ_h ≥ sup_ω ‖ĥ_ω - h⋆_ω‖²` and
`Ξ_b = ‖b̂ - b⋆‖²` are integrable functions of the data, then for every data-dependent `ω`,
`E‖â_ω - a⋆_ω‖² ≤ 2(E Ξ_h + E Ξ_b) = 2(e_h + e_b)`. -/
theorem prop_D6 {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {Ea Ξh Ξb : S → ℝ} (hΞh : Integrable Ξh μ) (hΞb : Integrable Ξb μ)
    (hEa : Integrable Ea μ) (hle : ∀ s, Ea s ≤ 2 * (Ξh s + Ξb s)) :
    ∫ s, Ea s ∂μ ≤ 2 * (∫ s, Ξh s ∂μ + ∫ s, Ξb s ∂μ) := by
  rw [← integral_add hΞh hΞb, ← integral_const_mul]
  exact integral_mono hEa ((hΞh.add hΞb).const_mul 2) hle

/-! ### Truncation and nets (Appendix D.2 / E.8.2) -/

/-- Expectation from a high-probability bound (used in (27) and Proposition E.25): if
`0 ≤ X`, `X ≤ a` on a good event `F`, `X ≤ b` everywhere and `P(Fᶜ) ≤ δ`, then
`E X ≤ a + b δ`. -/
theorem expectation_split {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsProbabilityMeasure μ] {X : S → ℝ} (hX : Integrable X μ) (_hX0 : ∀ s, 0 ≤ X s)
    {F : Set S} (hF : MeasurableSet F) {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hXa : ∀ s ∈ F, X s ≤ a) (hXb : ∀ s, X s ≤ b) (hδ : μ.real Fᶜ ≤ δ) :
    ∫ s, X s ∂μ ≤ a + b * δ := by
  rw [← integral_add_compl hF hX]
  have h1 : ∫ s in F, X s ∂μ ≤ a := by
    calc ∫ s in F, X s ∂μ ≤ ∫ _s in F, a ∂μ :=
          setIntegral_mono_on hX.integrableOn (integrable_const _) hF hXa
      _ = μ.real F * a := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * a := by gcongr; exact measureReal_le_one
      _ = a := one_mul a
  have h2 : ∫ s in Fᶜ, X s ∂μ ≤ b * δ := by
    calc ∫ s in Fᶜ, X s ∂μ ≤ ∫ _s in Fᶜ, b ∂μ :=
          setIntegral_mono_on hX.integrableOn (integrable_const _) hF.compl fun s _ => hXb s
      _ = μ.real Fᶜ * b := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ δ * b := by gcongr
      _ = b * δ := mul_comm _ _
  linarith

/-- The ε-net step of Proposition D.4: if `‖Ψ(ω)‖ ≤ r` on a set `N` that is an `ε`-net of `Ω`
and `Ψ` is `L`-Lipschitz on `Ω`, then `‖Ψ(ω)‖ ≤ r + Lε` on all of `Ω`. -/
theorem net_extension {E F : Type*} [PseudoMetricSpace E] [SeminormedAddCommGroup F]
    {Ω N : Set E} {Ψ : E → F} {L ε r : ℝ} (hL : 0 ≤ L) (hNΩ : N ⊆ Ω)
    (hnet : ∀ ω ∈ Ω, ∃ ω' ∈ N, dist ω ω' ≤ ε)
    (hLip : ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ‖Ψ ω - Ψ ω'‖ ≤ L * dist ω ω') (hN : ∀ ω' ∈ N, ‖Ψ ω'‖ ≤ r) :
    ∀ ω ∈ Ω, ‖Ψ ω‖ ≤ r + L * ε := by
  intro ω hω
  obtain ⟨ω', hω', hd⟩ := hnet ω hω
  calc ‖Ψ ω‖ = ‖Ψ ω' + (Ψ ω - Ψ ω')‖ := by congr 1; abel
    _ ≤ ‖Ψ ω'‖ + ‖Ψ ω - Ψ ω'‖ := norm_add_le _ _
    _ ≤ r + L * ε := add_le_add (hN ω' hω') ((hLip ω hω ω' (hNΩ hω')).trans (by gcongr))

/-! ### Corollary 3.2 -/

/-- **Corollary 3.2** (sample complexity of Algorithm 1). Suppose the bound of Theorem 2.4
holds and the generalization errors obey the rates of Proposition 3.1,
`e_h ≤ C₁ d⁴ (ln n_in)⁴ n_in^{-s_h γ_h}` and `e_b ≤ C₂ (ln n_out)⁴ n_out^{-s_b γ_b}`. Then

`(1/K) Σ E‖G_{1/L}(ω_k)‖² ≤ c [ ΔF/(ηK) + 4LG²η(D+B)²/n_g
                                + 8G² (C₁ d⁴ (ln n_in)⁴ n_in^{-s_hγ_h} + C₂ (ln n_out)⁴ n_out^{-s_bγ_b}) ]`,

i.e. `≲ ΔF/(ηK) + LG²η(D+B)²/n_g + G²(d⁴(ln n_in)⁴ n_in^{-s_hγ_h} + (ln n_out)⁴ n_out^{-s_bγ_b})`
with constants independent of `K, η, n_g, n_in, n_out, d`. -/
theorem corollary_3_2 {c ΔF η K L G D B ng eh eb rh rb avg : ℝ} (hc : 0 ≤ c) (_hη : 0 < η)
    (hL : 0 < L) (hηL : η ≤ 1 / (2 * L)) (hng : 1 ≤ ng) (heh : 0 ≤ eh) (heb : 0 ≤ eb)
    (hThm24 : avg ≤ c * (ΔF / (η * K) + 4 * G ^ 2 * (eh + eb)
      + 4 * L * G ^ 2 * η / ng * ((D + B) ^ 2 + 2 * (eh + eb))))
    (hrates : eh ≤ rh ∧ eb ≤ rb) :
    avg ≤ c * (ΔF / (η * K) + 4 * L * G ^ 2 * η * (D + B) ^ 2 / ng
      + 8 * G ^ 2 * (rh + rb)) := by
  have hngpos : 0 < ng := by linarith
  have hηL' : 2 * (η * L) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hηL hL.le
    rw [show 1 / (2 * L) * L = 1 / 2 by field_simp] at this
    linarith
  -- `8LG²η/n_g ≤ 4G²`
  have hcoef : 4 * L * G ^ 2 * η / ng * 2 ≤ 4 * G ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hngpos]
    have hG : 0 ≤ G ^ 2 := sq_nonneg G
    nlinarith [mul_le_mul_of_nonneg_left hηL' hG, mul_le_mul_of_nonneg_left hng hG]
  have hsum : eh + eb ≤ rh + rb := add_le_add hrates.1 hrates.2
  have hehb : 0 ≤ eh + eb := add_nonneg heh heb
  have key : 4 * G ^ 2 * (eh + eb) + 4 * L * G ^ 2 * η / ng * ((D + B) ^ 2 + 2 * (eh + eb))
      ≤ 4 * L * G ^ 2 * η * (D + B) ^ 2 / ng + 8 * G ^ 2 * (rh + rb) := by
    have e : 4 * L * G ^ 2 * η / ng * ((D + B) ^ 2 + 2 * (eh + eb))
        = 4 * L * G ^ 2 * η * (D + B) ^ 2 / ng + (4 * L * G ^ 2 * η / ng * 2) * (eh + eb) := by
      ring
    rw [e]
    have h1 : (4 * L * G ^ 2 * η / ng * 2) * (eh + eb) ≤ 4 * G ^ 2 * (eh + eb) :=
      mul_le_mul_of_nonneg_right hcoef hehb
    have h2 : 4 * G ^ 2 * (eh + eb) ≤ 4 * G ^ 2 * (rh + rb) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    nlinarith
  calc avg ≤ _ := hThm24
    _ ≤ c * (ΔF / (η * K) + 4 * L * G ^ 2 * η * (D + B) ^ 2 / ng + 8 * G ^ 2 * (rh + rb)) := by
        apply mul_le_mul_of_nonneg_left _ hc
        linarith

end BilevelNTK
