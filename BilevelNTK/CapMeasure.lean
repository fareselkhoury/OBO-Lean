/-
# Lemma I.4 and the per-pair bound of Lemma E.8: spherical caps

The area of a geodesic ball [61] (`hgeo`) and the area formula [36] (as the density bound
`hdens`) are hypotheses.

* `geoDist`, `sphCap`, `geoBall`: geodesic distance, Euclidean caps and geodesic balls on `S^p`.
* `chord_eq`, `geodesic_le_chord`: `‖x̂ - ŷ‖ = 2 sin(θ/2)` and, by Jordan's inequality,
  `d_g(x̂, ŷ) ≤ (π/2) ‖x̂ - ŷ‖`.
* `integral_sin_pow_le`, `ball_volume_eq`: `∫₀^r sin^{p-1} t dt ≤ r^p/p` and `v_p = w_{p-1}/p`.

Main results
* `lemma_I4`: Lemma I.4, `σ(B_{S^p}(ŷ, ε)) ≤ v_p (πε/2)^p` for `ε ≤ 2`.
* `lemma_E8_pair`: for independent `x̂_i`, `x̂_k` with a common law `ν ≤ Mσ`,
  `P(‖x̂_i - x̂_k‖ < ε) ≤ M v_p (πε/2)^p`.
-/
import BilevelNTK.SobolevAssembly
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Probability.Independence.Basic

open Set Real MeasureTheory ProbabilityTheory

noncomputable section

namespace BilevelNTK

/-- The geodesic distance on the sphere, `d_g(x̂, ŷ) = arccos⟨x̂, ŷ⟩`. -/
def geoDist {k : ℕ} (x y : Fin k → ℝ) : ℝ := arccos (x ⬝ᵥ y)

theorem dot_mem_Icc_of_unit {k : ℕ} {x y : Fin k → ℝ} (hx : vnorm x = 1) (hy : vnorm y = 1) :
    -1 ≤ x ⬝ᵥ y ∧ x ⬝ᵥ y ≤ 1 := by
  have := abs_dot_le_vnorm x y
  rw [hx, hy, mul_one, abs_le] at this
  exact this

theorem nsq_sub_of_unit {k : ℕ} {x y : Fin k → ℝ} (hx : vnorm x = 1) (hy : vnorm y = 1) :
    nsq (x - y) = 2 - 2 * (x ⬝ᵥ y) := by
  have hx2 : nsq x = 1 := by rw [← vnorm_sq, hx, one_pow]
  have hy2 : nsq y = 1 := by rw [← vnorm_sq, hy, one_pow]
  unfold nsq at *
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hx2, hy2, dotProduct_comm y x]; ring

/-- `‖x̂ - ŷ‖ = 2 sin(θ/2)`, `θ = d_g(x̂, ŷ)`. -/
theorem chord_eq {k : ℕ} {x y : Fin k → ℝ} (hx : vnorm x = 1) (hy : vnorm y = 1) :
    vnorm (x - y) = 2 * sin (geoDist x y / 2) := by
  obtain ⟨h1, h2⟩ := dot_mem_Icc_of_unit hx hy
  set θ := geoDist x y
  have hθ0 : 0 ≤ θ := arccos_nonneg _
  have hθπ : θ ≤ π := arccos_le_pi _
  have hcos : cos θ = x ⬝ᵥ y := cos_arccos h1 h2
  have hsin0 : 0 ≤ sin (θ / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hhalf : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
    have : θ = 2 * (θ / 2) := by ring
    rw [this, cos_two_mul]
    have := sin_sq_add_cos_sq (2 * (θ / 2) / 2)
    rw [show 2 * (θ / 2) / 2 = θ / 2 by ring] at this ⊢
    linarith
  have hsq : nsq (x - y) = (2 * sin (θ / 2)) ^ 2 := by
    rw [nsq_sub_of_unit hx hy, ← hcos, hhalf]; ring
  rw [vnorm, hsq, sqrt_sq (by positivity)]

/-- Jordan's inequality: `d_g(x̂, ŷ) ≤ (π/2)‖x̂ - ŷ‖`. -/
theorem geodesic_le_chord {k : ℕ} {x y : Fin k → ℝ} (hx : vnorm x = 1) (hy : vnorm y = 1) :
    geoDist x y ≤ π / 2 * vnorm (x - y) := by
  rw [chord_eq hx hy]
  have hθ0 : 0 ≤ geoDist x y := arccos_nonneg _
  have hθπ : geoDist x y ≤ π := arccos_le_pi _
  have hJ := mul_le_sin (x := geoDist x y / 2) (by linarith) (by linarith)
  have hπ := pi_pos
  calc geoDist x y = π / 2 * (2 * (2 / π * (geoDist x y / 2))) := by field_simp
    _ ≤ π / 2 * (2 * sin (geoDist x y / 2)) := by gcongr

/-- The Euclidean cap `B_{S^p}(ŷ, ε) = {x̂ ∈ S^p : ‖x̂ - ŷ‖ ≤ ε}`. -/
def sphCap {k : ℕ} (y : Fin k → ℝ) (ε : ℝ) : Set (Fin k → ℝ) := {x | vnorm x = 1 ∧ vnorm (x - y) ≤ ε}

/-- The geodesic ball `B_g(ŷ, r) = {x̂ ∈ S^p : d_g(x̂, ŷ) ≤ r}`. -/
def geoBall {k : ℕ} (y : Fin k → ℝ) (r : ℝ) : Set (Fin k → ℝ) := {x | vnorm x = 1 ∧ geoDist x y ≤ r}

theorem cap_subset_geodesicBall {k : ℕ} {y : Fin k → ℝ} (hy : vnorm y = 1) {ε : ℝ} :
    sphCap y ε ⊆ geoBall y (π / 2 * ε) := by
  rintro x ⟨hx, hxy⟩
  exact ⟨hx, (geodesic_le_chord hx hy).trans (by gcongr)⟩

/-- `∫₀^r sin^q t dt ≤ r^{q+1}/(q+1)` for `0 ≤ r ≤ π` (`sin t ≤ t`). -/
theorem integral_sin_pow_le {r : ℝ} (hr : 0 ≤ r) (hrπ : r ≤ π) (q : ℕ) :
    ∫ t in (0 : ℝ)..r, sin t ^ q ≤ r ^ (q + 1) / (q + 1) := by
  have h : ∫ t in (0 : ℝ)..r, sin t ^ q ≤ ∫ t in (0 : ℝ)..r, t ^ q := by
    apply intervalIntegral.integral_mono_on hr
    · exact (continuous_sin.pow q).intervalIntegrable _ _
    · exact (continuous_pow q).intervalIntegrable _ _
    · intro t ht
      exact pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hrπ)) (sin_le ht.1) q
  rw [integral_pow] at h
  simpa using h

/-- `v_p = w_{p-1}/p` with `w_{p-1} = 2π^{p/2}/Γ(p/2)` and `v_p = π^{p/2}/Γ(p/2 + 1)`
(using `Γ(x+1) = xΓ(x)`). -/
theorem ball_volume_eq {p : ℕ} (hp : 0 < p) :
    π ^ ((p : ℝ) / 2) / Gamma ((p : ℝ) / 2 + 1) = (2 * π ^ ((p : ℝ) / 2) / Gamma ((p : ℝ) / 2)) / p := by
  have hp2 : (p : ℝ) / 2 ≠ 0 := by positivity
  have hG : Gamma ((p : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  rw [Gamma_add_one hp2]
  field_simp

/-- **Lemma I.4**: for `0 < ε ≤ 2`, `σ(B_{S^p}(ŷ, ε)) ≤ v_p (πε/2)^p`, given the formula
`σ(B_g(ŷ, r)) = w_{p-1} ∫₀^r sin^{p-1} t dt` for `r ∈ [0, π]` ([61], hypothesis `hgeo`) and
`v_p = w_{p-1}/p`. -/
theorem lemma_I4 {q : ℕ} {σ : Measure (Fin (q + 2) → ℝ)} {w v : ℝ} (hw : 0 ≤ w)
    (hv : v = w / (q + 1))
    (hgeo : ∀ y : Fin (q + 2) → ℝ, vnorm y = 1 → ∀ r, 0 ≤ r → r ≤ π →
      σ (geoBall y r) ≤ ENNReal.ofReal (w * ∫ t in (0 : ℝ)..r, sin t ^ q))
    {y : Fin (q + 2) → ℝ} (hy : vnorm y = 1) {ε : ℝ} (hε : 0 ≤ ε) (hε2 : ε ≤ 2) :
    σ (sphCap y ε) ≤ ENNReal.ofReal (v * (π / 2 * ε) ^ (q + 1)) := by
  have hr0 : 0 ≤ π / 2 * ε := by positivity
  have hrπ : π / 2 * ε ≤ π := by nlinarith [pi_pos]
  calc σ (sphCap y ε) ≤ σ (geoBall y (π / 2 * ε)) := measure_mono (cap_subset_geodesicBall hy)
    _ ≤ ENNReal.ofReal (w * ∫ t in (0 : ℝ)..π / 2 * ε, sin t ^ q) := hgeo y hy _ hr0 hrπ
    _ ≤ ENNReal.ofReal (v * (π / 2 * ε) ^ (q + 1)) := by
        apply ENNReal.ofReal_le_ofReal
        have := integral_sin_pow_le hr0 hrπ q
        rw [hv]
        calc w * ∫ t in (0 : ℝ)..π / 2 * ε, sin t ^ q ≤ w * ((π / 2 * ε) ^ (q + 1) / (q + 1)) :=
              mul_le_mul_of_nonneg_left this hw
          _ = w / (q + 1) * (π / 2 * ε) ^ (q + 1) := by ring

/-- **Lemma E.8, per-pair bound**: if `x̂_i, x̂_k` are independent with common law `ν` supported on
`S^p` and `ν(A) ≤ M σ(A)` (density bound `lemma_E8_density`), then
`P(‖x̂_i - x̂_k‖ < ε) ≤ M v_p (πε/2)^p` (Fubini over the product law, then Lemma I.4). -/
theorem lemma_E8_pair {q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → Fin (q + 2) → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y P) (hlaw : P.map Y = P.map X)
    (hsph : ∀ᵐ a ∂(P.map X), vnorm a = 1)
    {σ : Measure (Fin (q + 2) → ℝ)} {M w v : ℝ} (hM : 0 ≤ M) (hw : 0 ≤ w)
    (hv : v = w / (q + 1))
    (hdens : ∀ A, MeasurableSet A → P.map X A ≤ ENNReal.ofReal M * σ A)
    (hgeo : ∀ y : Fin (q + 2) → ℝ, vnorm y = 1 → ∀ r, 0 ≤ r → r ≤ π →
      σ (geoBall y r) ≤ ENNReal.ofReal (w * ∫ t in (0 : ℝ)..r, sin t ^ q))
    {ε : ℝ} (hε : 0 ≤ ε) (hε2 : ε ≤ 2) :
    P.real {ω | vnorm (X ω - Y ω) < ε} ≤ M * (v * (π / 2 * ε) ^ (q + 1)) := by
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  set ν := P.map X
  have hνprob : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hX.aemeasurable
  have hcont : Continuous fun z : (Fin (q + 2) → ℝ) × (Fin (q + 2) → ℝ) => vnorm (z.1 - z.2) := by
    unfold vnorm nsq
    exact (((continuous_fst.sub continuous_snd).dotProduct
      (continuous_fst.sub continuous_snd))).sqrt
  set D := {z : (Fin (q + 2) → ℝ) × (Fin (q + 2) → ℝ) | vnorm (z.1 - z.2) < ε}
  have hD : MeasurableSet D := measurableSet_lt hcont.measurable measurable_const
  have hpair : P.map (fun ω => (X ω, Y ω)) = ν.prod ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hind, hlaw]
  have hset : {ω | vnorm (X ω - Y ω) < ε} = (fun ω => (X ω, Y ω)) ⁻¹' D := rfl
  have hP : P {ω | vnorm (X ω - Y ω) < ε} = (ν.prod ν) D := by
    rw [hset, ← Measure.map_apply (hX.prodMk hY) hD, hpair]
  have hsec : ∀ᵐ a ∂ν, ν (Prod.mk a ⁻¹' D) ≤ ENNReal.ofReal (M * (v * (π / 2 * ε) ^ (q + 1))) := by
    filter_upwards [hsph] with a ha
    have hsub : Prod.mk a ⁻¹' D ⊆ sphCap a ε ∪ {b | vnorm b ≠ 1} := by
      intro b hb
      by_cases hb1 : vnorm b = 1
      · left
        refine ⟨hb1, ?_⟩
        have : vnorm (b - a) = vnorm (a - b) := by rw [← vnorm_neg, neg_sub]
        rw [this]; exact le_of_lt hb
      · right; exact hb1
    have hnull : ν {b | vnorm b ≠ 1} = 0 := by
      rw [← ae_iff] at *; exact hsph
    have hcapm : MeasurableSet (sphCap a ε) := by
      have hc1 : Continuous fun b : Fin (q + 2) → ℝ => vnorm b := by
        unfold vnorm nsq; exact (continuous_id.dotProduct continuous_id).sqrt
      have hc2 : Continuous fun b : Fin (q + 2) → ℝ => vnorm (b - a) := by
        unfold vnorm nsq
        exact ((continuous_id.sub continuous_const).dotProduct
          (continuous_id.sub continuous_const)).sqrt
      exact (measurableSet_eq_fun hc1.measurable measurable_const).inter
        (measurableSet_le hc2.measurable measurable_const)
    calc ν (Prod.mk a ⁻¹' D) ≤ ν (sphCap a ε ∪ {b | vnorm b ≠ 1}) := measure_mono hsub
      _ ≤ ν (sphCap a ε) + ν {b | vnorm b ≠ 1} := measure_union_le _ _
      _ = ν (sphCap a ε) := by rw [hnull, add_zero]
      _ ≤ ENNReal.ofReal M * σ (sphCap a ε) := hdens _ hcapm
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (v * (π / 2 * ε) ^ (q + 1)) := by
          gcongr; exact lemma_I4 hw hv hgeo ha hε hε2
      _ = ENNReal.ofReal (M * (v * (π / 2 * ε) ^ (q + 1))) := (ENNReal.ofReal_mul hM).symm
  have hbound : P {ω | vnorm (X ω - Y ω) < ε} ≤ ENNReal.ofReal (M * (v * (π / 2 * ε) ^ (q + 1))) := by
    rw [hP, Measure.prod_apply hD]
    calc ∫⁻ a, ν (Prod.mk a ⁻¹' D) ∂ν ≤ ∫⁻ _a, ENNReal.ofReal (M * (v * (π / 2 * ε) ^ (q + 1))) ∂ν :=
          lintegral_mono_ae hsec
      _ = ENNReal.ofReal (M * (v * (π / 2 * ε) ^ (q + 1))) := by
          rw [lintegral_const, measure_univ, mul_one]
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbound

end BilevelNTK
