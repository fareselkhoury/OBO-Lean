/-
# Corollary E.10, Propositions E.25 and D.4, Corollary 3.2: end-to-end statements

The lemmas of the previous files are assembled into single statements. Event-level hypotheses are
imposed only at `δ = δ⋆`, where the paper needs them (`m ≥ poly(n, 1/δ⋆)`). The bounds of [58]
on `P(Rᶜ)` and `P(Cᶜ)` are hypotheses.

* `lemma_E8_full`: Lemma E.8 (probability part), `P(∃ i < k, ‖x̂_i - x̂_k‖ < ε) ≤ δ`.
* `prob_Etheta0`, `prob_R`, `prob_C`: the failure probabilities of the favorable events.
* `prop_D4_eq28`, `D4_algebra`: Equations (25)–(28) of Proposition D.4.

Main results
* `corollary_E10_prob`: Corollary E.10, `P(λ₀ < λ⋆) ≤ δ`.
* `prop_E25`: Proposition E.25, `E‖f̃ - f⋆‖² ≤ 2(24C₂² + 27C₁²A₁)(ln n)⁴ n^{-α}` at `δ⋆`.
* `prop_D4`, `prop_D4_final`: Proposition D.4, `E sup_ω ‖ĥ_ω - h⋆_ω‖² ≤ C d⁴ (ln n)⁴ n^{-2r}`.
* `corollary_3_2_rates`: Corollary 3.2 with the explicit rates of Proposition 3.1.
-/
import BilevelNTK.LipschitzSphere
import BilevelNTK.GaussianTail

open Set Real MeasureTheory ProbabilityTheory

noncomputable section

namespace BilevelNTK

/-! ## Lemma E.8 end-to-end -/

/-- **Lemma E.8** (probability part): `n` points `x̂_i = ϕ(x_i)` on `S^p`, pairwise independent with
common law `ν ≤ M σ`; for `0 ≤ ε ≤ min(2, (2δ/(c n²))^{1/p})`, `c = M v_p (π/2)^p`, the event that
two of them are `ε`-close has probability at most `δ`. (The antipodal case is excluded
deterministically by `lemma_E8_antipodal`.) -/
theorem lemma_E8_full {q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → Fin (q + 2) → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : ∀ i k, i < k → IndepFun (X i) (X k) P)
    (hlaw : ∀ i, P.map (X i) = P.map (X ⟨0, hn⟩))
    (hsph : ∀ᵐ a ∂(P.map (X ⟨0, hn⟩)), vnorm a = 1)
    {σ : Measure (Fin (q + 2) → ℝ)} {M w v δ ε : ℝ} (hM : 0 < M) (hw : 0 ≤ w)
    (hv : v = w / (q + 1)) (hvpos : 0 < v)
    (hdens : ∀ A, MeasurableSet A → P.map (X ⟨0, hn⟩) A ≤ ENNReal.ofReal M * σ A)
    (hgeo : ∀ y : Fin (q + 2) → ℝ, vnorm y = 1 → ∀ r, 0 ≤ r → r ≤ π →
      σ (geoBall y r) ≤ ENNReal.ofReal (w * ∫ t in (0 : ℝ)..r, sin t ^ q))
    (hδ : 0 < δ) (hε : 0 ≤ ε) (hε2 : ε ≤ 2)
    (hεle : ε ≤ (2 * δ / (M * v * (π / 2) ^ (q + 1) * (n : ℝ) ^ 2)) ^ (1 / ((q + 1 : ℕ) : ℝ))) :
    P.real (⋃ i, ⋃ k, ⋃ (_ : i < k), {ω | vnorm (X i ω - X k ω) < ε}) ≤ δ := by
  set c := M * v * (π / 2) ^ (q + 1)
  have hc : 0 < c := by positivity
  have hpair : ∀ i k, i < k → P.real {ω | vnorm (X i ω - X k ω) < ε} ≤ c * ε ^ (q + 1) := by
    intro i k hik
    have := lemma_E8_pair (hX i) (hX k) (hind i k hik) (by rw [hlaw k, hlaw i])
      (by rw [hlaw i]; exact hsph) hM.le hw hv
      (by rw [hlaw i]; exact hdens) hgeo hε hε2
    calc _ ≤ M * (v * (π / 2 * ε) ^ (q + 1)) := this
      _ = c * ε ^ (q + 1) := by simp only [c]; rw [mul_pow]; ring
  calc _ ≤ c * ε ^ (q + 1) * ((n : ℝ) ^ 2 / 2) := lemma_E8_union hc.le hε hpair
    _ ≤ δ := lemma_E8_eps (Nat.succ_pos q) hc (by exact_mod_cast hn) hδ hε hεle

/-! ## Corollary E.10 (probability form) -/

/-- **Corollary E.10** (probability part, combining Lemmas E.8 and E.9): for `n` pairwise
independent, identically distributed inputs with `‖x_i‖ ≤ A`, whose normalized law satisfies
`ϕ_#μ ≤ M σ` (area formula, [36]), if `0 < ε ≤ min(1, 2/√(A²+1))` and
`ε ≤ (2δ/(M v_p (π/2)^p n²))^{1/p}`, then `P(λ₀ < h(ε)) ≤ δ`. -/
theorem corollary_E10_prob {q n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Xd : Fin n → Ω → Fin (q + 1) → ℝ}
    (hX : ∀ i, Measurable (Xd i)) (hind : ∀ i k, i < k → IndepFun (Xd i) (Xd k) P)
    (hlaw : ∀ i, P.map (Xd i) = P.map (Xd ⟨0, hn⟩)) {A : ℝ} (hA : ∀ i ω, nsq (Xd i ω) ≤ A ^ 2)
    {σ σS : Measure (Fin (q + 2) → ℝ)} {M w v δ ε : ℝ} (hM : 0 < M) (hw : 0 ≤ w)
    (hv : v = w / (q + 1)) (hvpos : 0 < v)
    (hdens : ∀ S, MeasurableSet S → P.map (fun ω => xhat (Xd ⟨0, hn⟩ ω)) S ≤ ENNReal.ofReal M * σ S)
    (hgeo : ∀ y : Fin (q + 2) → ℝ, vnorm y = 1 → ∀ r, 0 ≤ r → r ≤ π →
      σ (geoBall y r) ≤ ENNReal.ofReal (w * ∫ t in (0 : ℝ)..r, sin t ^ q))
    (hpolar : GaussianPolar (q + 1) σS) (h : ℝ → ℝ) (hh : ∀ ε, 0 < ε → ε ≤ 1 → 0 ≤ h ε)
    (hE6 : ∀ xs : Fin n → Fin (q + 1) → ℝ, ∀ ε, 0 < ε → ε ≤ 1 →
      EpsSeparated (fun i => xhat (xs i)) ε → ∀ c : Fin n → ℝ,
      h ε * nsq c ≤ ∫ w, (∑ i, c i * (sqrt ((q + 1 : ℕ) + 1) * relu (w ⬝ᵥ xhat (xs i)))) ^ 2 ∂σS)
    (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hεA : ε ≤ 2 / sqrt (A ^ 2 + 1))
    (hεle : ε ≤ (2 * δ / (M * v * (π / 2) ^ (q + 1) * (n : ℝ) ^ 2)) ^ (1 / ((q + 1 : ℕ) : ℝ))) :
    P.real {ω | h ε ≤ lamMin (gram_isHermitian (Kf := KNTK) (xs := fun i => Xd i ω) KNTK_symm) hn}ᶜ
      ≤ δ := by
  have hmx : Measurable (xhat (p := q + 1)) := contDiff_xhat.continuous.measurable
  set Y : Fin n → Ω → Fin (q + 2) → ℝ := fun i ω => xhat (Xd i ω)
  have hY : ∀ i, Measurable (Y i) := fun i => hmx.comp (hX i)
  have hYlaw : ∀ i, P.map (Y i) = P.map (Y ⟨0, hn⟩) := by
    intro i
    change P.map (xhat ∘ Xd i) = P.map (xhat ∘ Xd _)
    rw [← Measure.map_map hmx (hX i), ← Measure.map_map hmx (hX _), hlaw i]
  have hsphm : MeasurableSet {a : Fin (q + 2) → ℝ | vnorm a = 1} :=
    measurableSet_eq_fun continuous_vnorm.measurable measurable_const
  have hsph : ∀ᵐ a ∂(P.map (Y ⟨0, hn⟩)), vnorm a = 1 :=
    (ae_map_iff (hY _).aemeasurable hsphm).2 (Filter.Eventually.of_forall fun ω =>
      (lemma_G7_sphere _ (vnorm_sq _).ge).1)
  have hbad := lemma_E8_full hn hY (fun i k hik => (hind i k hik).comp hmx hmx) hYlaw hsph hM hw
    hv hvpos hdens hgeo hδ hε.le (by linarith) hεle
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hbad
  intro ω hω
  by_contra hgood
  apply hω
  have hsep : EpsSeparated (fun i => xhat (Xd i ω)) ε := by
    intro i k hik
    refine ⟨?_, hεA.trans (lemma_E8_antipodal (hA i ω) (hA k ω))⟩
    rcases lt_or_gt_of_ne hik with hlt | hlt
    · by_contra hc
      push_neg at hc
      exact hgood (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨hlt, hc⟩⟩⟩)
    · by_contra hc
      push_neg at hc
      have : vnorm (Y k ω - Y i ω) < ε := by
        rw [← vnorm_neg, neg_sub]; exact hc
      exact hgood (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hlt, this⟩⟩⟩)
  exact lemma_E9 hn (fun i => Xd i ω) hpolar h hh (hE6 _) hsep hε hε1 le_rfl

/-! ## The favorable events of Proposition E.25 -/

/-- `P(E_θ₀ᶜ) ≤ δ` (Lemma E.16 and `m ≥ (p+2)²/(2πδ²)`), with
`E_θ₀ = {|θ₀,j| < √(3 ln m) for all j}`. -/
theorem prob_Etheta0 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {Z : Fin k → Ω → ℝ} (hZ : ∀ j, Measurable (Z j))
    (hlaw : ∀ j, P.map (Z j) = ProbabilityTheory.gaussianReal 0 1) {m p δ : ℝ} (hp : 0 ≤ p)
    (hδ : 0 < δ) (hm : 2 ≤ m) (hk : (k : ℝ) ≤ m * (p + 2) / 2)
    (hmδ : (p + 2) ^ 2 / (2 * π * δ ^ 2) ≤ m) :
    P.real {ω | ∀ j, |Z j ω| < sqrt (3 * log m)}ᶜ ≤ δ := by
  have e : {ω | ∀ j, |Z j ω| < sqrt (3 * log m)}ᶜ = {ω | ∃ j, sqrt (3 * log m) ≤ |Z j ω|} := by
    ext ω; simp [not_forall, not_lt]
  rw [e]
  exact (lemma_E16 hZ hlaw hm hk).trans (m_cond_gauss hp hδ hmδ)

/-- `P(Rᶜ) ≤ δ` from `P(Rᶜ) ≤ m^{pϱ} exp(-2m^{2τ-1})` ([58, Lemma C.2]) and Lemma I.7. -/
theorem prob_R {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {R : Set Ω}
    {p ϱ τ δ m : ℝ} (hp : 1 ≤ p) (hϱ : 0 < ϱ) (hτ : 1 / 2 < τ) (hδ : 0 < δ) (hm1 : 1 ≤ m)
    (hR : P.real Rᶜ ≤ m ^ (p * ϱ) * exp (-2 * m ^ (2 * τ - 1)))
    (hmM : (max 0 (p * ϱ / (2 * τ - 1) * (log (p * ϱ / (2 * τ - 1)) - 1) + log (1 / δ)))
      ^ (1 / (2 * τ - 1)) ≤ m) : P.real Rᶜ ≤ δ :=
  hR.trans (lemma_I7 hp hϱ hτ hδ hm1 hmM)

/-- `P(Cᶜ) ≤ δ` from `P(Cᶜ) ≤ 4 m^{-pϱ}` ([58, Lemma C.3]) and `m ≥ (4/δ)^{1/(pϱ)}`. -/
theorem prob_C {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {C : Set Ω} {q δ m : ℝ}
    (hq : 0 < q) (hδ : 0 < δ) (hC : P.real Cᶜ ≤ 4 * m ^ (-q)) (hm : (4 / δ) ^ (1 / q) ≤ m) :
    P.real Cᶜ ≤ δ :=
  hC.trans (m_cond_poly hq hδ hm)

/-! ## Proposition E.25 end-to-end -/

/-- **Proposition E.25**. All event-level hypotheses are imposed only at `δ⋆` (so that the width
conditions `m ≥ poly(n, 1/δ⋆)` are only needed there): the favorable event
`E = A ∩ B ∩ C ∩ D` (`E_θ₀`, `R`, `C`, `E_λ₀`; each complement of probability `≤ δ⋆`, see
`prob_Etheta0`, `prob_R`, `prob_C`, `corollary_E10_prob`) on which
`‖f^{NN} - f^{NTK}‖² ≤ C₂² m^{-1/12} ln m` (Remark E.23 + Lemma E.19), the NTK event `E_NTK`
(`P ≥ 1 - δ⋆`, Lemma E.21) on which `‖f^{NTK} - f⋆‖² ≤ C₁² ln⁴(6/δ⋆) n^{-α}`, the bound
`‖f^{NTK}‖² ≤ K n^γ` (Lemma E.15) and `‖f⋆‖² ≤ B² ≤ 3K n^γ`. Then `δ⋆ ∈ (0,1)` and
`E‖1_E f^{NN} - f⋆‖² ≤ 2(24C₂² + 27C₁²A₁)(ln n)⁴ n^{-α}`. -/
theorem prop_E25 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Type*} [NormedAddCommGroup V] {fNN fNTK : Ω → V} {fstar : V}
    (hNN : AEStronglyMeasurable fNN P) (hNTK : AEStronglyMeasurable fNTK P)
    {A B C D ENTK : Set Ω}
    (hAm : MeasurableSet A) (hBm : MeasurableSet B) (hCm : MeasurableSet C) (hDm : MeasurableSet D)
    (hNm : MeasurableSet ENTK)
    {C₁ C₂ K Bs α γ n m δs : ℝ} (hδs : δs = deltaStar (C₁ ^ 2) (12 * K) α γ n)
    (hC₁ : 0 < C₁) (hK : 0 < K) (hα : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ)
    (hαγ : (α + γ) / 3 < 4 / 3) (hn : 3 ≤ n)
    (hn1 : 4 * C₁ ^ 2 * log 6 ^ 3 / (12 * K) < n ^ (α + γ))
    (hn2 : (exp 1 / (12 * K / (18 * C₁ ^ 2)) ^ (1 / 3 : ℝ)) ^ (1 / ((α + γ) / 3)) ≤ n)
    (hm : n ^ (12 : ℝ) * log n ^ ((12 : ℝ) * 1) ≤ m) (hm1 : 1 ≤ m)
    (hstar : ‖fstar‖ ≤ Bs) (hBs : Bs ^ 2 ≤ 3 * (K * n ^ γ))
    (hbd : ∀ ω, ‖fNTK ω‖ ^ 2 ≤ K * n ^ γ)
    (hon : ∀ ω ∈ A ∩ B ∩ C ∩ D, ‖fNN ω - fNTK ω‖ ^ 2 ≤ C₂ ^ 2 * (m ^ (-(1 / 12 : ℝ)) * log m))
    (hntk : ∀ ω ∈ ENTK, ‖fNTK ω - fstar‖ ^ 2 ≤ C₁ ^ 2 * log (6 / δs) ^ 4 * n ^ (-α))
    (hPA : P.real Aᶜ ≤ δs) (hPB : P.real Bᶜ ≤ δs) (hPC : P.real Cᶜ ≤ δs) (hPD : P.real Dᶜ ≤ δs)
    (hPN : P.real ENTKᶜ ≤ δs) :
    let κ' := (12 * K / (18 * C₁ ^ 2)) ^ (1 / 3 : ℝ)
    let A₁ := 4 * (4 / 3 : ℝ) ^ 3 + 3 * (4 / 3) ^ 4 + 12 * ((4 / 3) ^ 2 + (4 / 3) ^ 3) * |log κ'|
      + (12 * (4 / 3) + 18 * (4 / 3) ^ 2) * log κ' ^ 2 + (4 + 12 * (4 / 3)) * |log κ'| ^ 3
      + 3 * log κ' ^ 4
    0 < δs ∧ δs < 1 ∧
      ∫ ω, ‖(A ∩ B ∩ C ∩ D).indicator fNN ω - fstar‖ ^ 2 ∂P
        ≤ 2 * (24 * C₂ ^ 2 + 27 * C₁ ^ 2 * A₁) * log n ^ 4 * n ^ (-α) := by
  intro κ' A₁
  have hn0 : 0 < n := by linarith
  have hKn : 0 < K * n ^ γ := by positivity
  have hpos : 0 < δs := by rw [hδs]; exact deltaStar_pos (by positivity) (by positivity) hn0
  set b := sqrt (K * n ^ γ)
  have hb2 : b ^ 2 = K * n ^ γ := sq_sqrt hKn.le
  have hE : MeasurableSet (A ∩ B ∩ C ∩ D) := ((hAm.inter hBm).inter hCm).inter hDm
  have hPE : P.real (A ∩ B ∩ C ∩ D)ᶜ ≤ 4 * δs := by
    have := prob_compl_inter4 (P := P) (A := A) (B := B) (C := C) (D := D)
    linarith
  have hbd' : ∀ ω, ‖fNTK ω‖ ≤ b := fun ω => (Real.le_sqrt (norm_nonneg _) hKn.le).2 (hbd ω)
  have hlogm : 0 ≤ log m := log_nonneg hm1
  have h1 := prop_E25_decomp hNN hNTK hE hNm (by positivity) (sqrt_nonneg _)
    (by positivity) hstar hon hbd' hntk hPE hPN
  have h2 := E25_absorb (a := C₂ ^ 2 * (m ^ (-(1 / 12 : ℝ)) * log m)) (b := b) (B := Bs)
    (c := C₁ ^ 2 * log (6 / δs) ^ 4 * n ^ (-α)) hpos.le (by rw [hb2]; exact hBs)
  have e : C₁ ^ 2 * log (6 / δs) ^ 4 * n ^ (-α) + 12 * b ^ 2 * δs
      = phiI1 (C₁ ^ 2) (12 * K) α γ n δs := by
    rw [hb2, phiI1]; ring
  rw [e] at h2
  have hdec := h1.trans h2
  rw [hδs] at hdec ⊢
  exact prop_E25_rate hC₁ hK hα hα1 hγ hαγ hn hn1 hn2 hm
    (fun δ => ∫ ω, ‖(A ∩ B ∩ C ∩ D).indicator fNN ω - fstar‖ ^ 2 ∂P) hdec

/-! ## Proposition D.4 end-to-end -/

/-- Equations (25)–(27) of **Proposition D.4** for a fixed `δ`. `ĥ_ω`, `h^NTK_ω`, `h⋆_ω` are indexed by
`ω ∈ Ω`; `E_h` is the favorable event of the network (Prop. E.25, first part: `‖ĥ - h^NTK‖² ≤ a`
uniformly in `ω` on `E_h`, `ĥ = 0` off `E_h`); `‖h^NTK_ω‖ ≤ b` (Lemma E.15); `‖h⋆_ω‖ ≤ D`
(Lemma F.3); on `E_{λ₀}` the map `ω ↦ h^NTK_ω - h⋆_ω` is `L`-Lipschitz (Lemma D.3, `L ≤ L⋆_Ψ`); the
net points `ω_k` have events `E_k` (Lemma E.21 with deviation `δ/N`); `Lε = n^{-r}`. -/
theorem prop_D4_eq28 {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {E : Type*} [PseudoMetricSpace E] {V : Type*} [NormedAddCommGroup V] {Ωp : Set E} [Nonempty Ωp]
    {hhat hNTK : E → S → V} {hstar : E → V}
    {Eh Elam : Set S} (hEh : MeasurableSet Eh) (hElam : MeasurableSet Elam)
    {N : ℕ} (hN : 0 < N) {ωk : Fin N → E} (hωk : ∀ k, ωk k ∈ Ωp) {Ek : Fin N → Set S}
    (hEk : ∀ k, MeasurableSet (Ek k))
    {a b c₂ Dst n r L ε δ ℓ : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b) (_hD : 0 ≤ Dst) (hL : 0 ≤ L)
    (_hδ : 0 ≤ δ)
    (hD1m : AEStronglyMeasurable (fun s => ⨆ ω : Ωp, ‖hhat ω s - hNTK ω s‖ ^ 2) P)
    (hD2m : AEStronglyMeasurable (fun s => ⨆ ω : Ωp, ‖hNTK ω s - hstar ω‖ ^ 2) P)
    (hon : ∀ s ∈ Eh, ∀ ω ∈ Ωp, ‖hhat ω s - hNTK ω s‖ ^ 2 ≤ a)
    (hoff : ∀ s ∉ Eh, ∀ ω ∈ Ωp, hhat ω s = 0)
    (hbd : ∀ s, ∀ ω ∈ Ωp, ‖hNTK ω s‖ ≤ b) (hstarb : ∀ ω ∈ Ωp, ‖hstar ω‖ ≤ Dst)
    (hnet : ∀ ω ∈ Ωp, ∃ k, dist ω (ωk k) ≤ ε)
    (hLip : ∀ s ∈ Elam, ∀ ω ∈ Ωp, ∀ ω' ∈ Ωp,
      ‖(hNTK ω s - hstar ω) - (hNTK ω' s - hstar ω')‖ ≤ L * dist ω ω')
    (hk : ∀ k, ∀ s ∈ Ek k, ‖hNTK (ωk k) s - hstar (ωk k)‖ ≤ c₂ * ℓ ^ 2 * n ^ (-r))
    (hLε : L * ε = n ^ (-r))
    (hPEh : P.real Ehᶜ ≤ 4 * δ) (hPEk : ∀ k, P.real (Ek k)ᶜ ≤ δ / N) (hPElam : P.real Elamᶜ ≤ δ) :
    ∫ s, ⨆ ω : Ωp, ‖hhat ω s - hstar ω‖ ^ 2 ∂P
      ≤ 2 * (a + b ^ 2 * (4 * δ)) + 2 * (2 * c₂ ^ 2 * ℓ ^ 4 * (n ^ (-r)) ^ 2 + 2 * (n ^ (-r)) ^ 2
          + 2 * (b ^ 2 + Dst ^ 2) * (2 * δ)) := by
  set D1 : S → ℝ := fun s => ⨆ ω : Ωp, ‖hhat ω s - hNTK ω s‖ ^ 2
  set D2 : S → ℝ := fun s => ⨆ ω : Ωp, ‖hNTK ω s - hstar ω‖ ^ 2
  -- pointwise bounds on the summands
  have hu : ∀ s, ∀ ω ∈ Ωp, ‖hhat ω s - hNTK ω s‖ ^ 2 ≤ a + b ^ 2 := by
    intro s ω hω
    by_cases hs : s ∈ Eh
    · linarith [hon s hs ω hω, sq_nonneg b]
    · rw [hoff s hs ω hω, zero_sub, norm_neg]
      have := pow_le_pow_left₀ (norm_nonneg _) (hbd s ω hω) 2
      linarith
  have hv : ∀ s, ∀ ω ∈ Ωp, ‖hNTK ω s - hstar ω‖ ^ 2 ≤ 2 * (b ^ 2 + Dst ^ 2) := by
    intro s ω hω
    have h1 : ‖hNTK ω s - hstar ω‖ ≤ b + Dst :=
      (norm_sub_le _ _).trans (add_le_add (hbd s ω hω) (hstarb ω hω))
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (b - Dst)]
  have hbdd1 : ∀ s, BddAbove (range fun ω : Ωp => ‖hhat ω s - hNTK ω s‖ ^ 2) :=
    fun s => ⟨a + b ^ 2, by rintro _ ⟨ω, rfl⟩; exact hu s ω ω.2⟩
  have hbdd2 : ∀ s, BddAbove (range fun ω : Ωp => ‖hNTK ω s - hstar ω‖ ^ 2) :=
    fun s => ⟨2 * (b ^ 2 + Dst ^ 2), by rintro _ ⟨ω, rfl⟩; exact hv s ω ω.2⟩
  have hD1nn : ∀ s, 0 ≤ D1 s := fun s => Real.iSup_nonneg fun ω => sq_nonneg _
  have hD2nn : ∀ s, 0 ≤ D2 s := fun s => Real.iSup_nonneg fun ω => sq_nonneg _
  have hD1le : ∀ s, D1 s ≤ a + b ^ 2 := fun s => ciSup_le fun ω => hu s ω ω.2
  have hD2le : ∀ s, D2 s ≤ 2 * (b ^ 2 + Dst ^ 2) := fun s => ciSup_le fun ω => hv s ω ω.2
  have hi1 : Integrable D1 P := Integrable.of_bound hD1m (a + b ^ 2)
    (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hD1nn s)]; exact hD1le s)
  have hi2 : Integrable D2 P := Integrable.of_bound hD2m (2 * (b ^ 2 + Dst ^ 2))
    (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hD2nn s)]; exact hD2le s)
  -- (26)
  have h26 : ∫ s, D1 s ∂P ≤ a + b ^ 2 * (4 * δ) := by
    refine expectation_split' hi1 hEh ha (sq_nonneg b) (fun s hs => ciSup_le fun ω => hon s hs ω ω.2)
      (fun s hs => ciSup_le fun ω => ?_) hPEh
    rw [hoff s hs ω ω.2, zero_sub, norm_neg]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbd s ω ω.2) 2
  -- (27)
  set F := (⋂ k, Ek k) ∩ Elam
  have hFm : MeasurableSet F := (MeasurableSet.iInter hEk).inter hElam
  have hPF : P.real Fᶜ ≤ 2 * δ := by
    have h1 := net_union_bound hN hPEk
    have := prop_E22_prob (P := P) (A := ⋂ k, Ek k) (B := Elam)
    linarith
  have hgood : ∀ s ∈ F, D2 s ≤ 2 * c₂ ^ 2 * ℓ ^ 4 * (n ^ (-r)) ^ 2 + 2 * (n ^ (-r)) ^ 2 := by
    intro s hs
    have hs1 : ∀ k, s ∈ Ek k := fun k => mem_iInter.1 hs.1 k
    have key := prop_D4_sup_on_good (Ψ := fun ω => hNTK ω s - hstar ω) (Ω := Ωp)
      (N := range ωk) (c₂ := c₂) (ℓ := ℓ) hL
      (by rintro _ ⟨k, rfl⟩; exact hωk k)
      (fun ω hω => by obtain ⟨k, hk'⟩ := hnet ω hω; exact ⟨ωk k, ⟨k, rfl⟩, hk'⟩)
      (hLip s hs.2) (by rintro _ ⟨k, rfl⟩; exact hk k s (hs1 k)) hLε
    exact ciSup_le fun ω => key ω ω.2
  have h27 : ∫ s, D2 s ∂P ≤ (2 * c₂ ^ 2 * ℓ ^ 4 * (n ^ (-r)) ^ 2 + 2 * (n ^ (-r)) ^ 2)
      + 2 * (b ^ 2 + Dst ^ 2) * (2 * δ) :=
    expectation_split' hi2 hFm (by positivity) (by positivity) hgood (fun s _ => hD2le s) hPF
  -- (25)
  have h25 : ∀ s, ⨆ ω : Ωp, ‖hhat ω s - hstar ω‖ ^ 2 ≤ 2 * D1 s + 2 * D2 s := by
    intro s
    refine ciSup_le fun ω => ?_
    have e1 : ‖hhat ω s - hNTK ω s‖ ^ 2 ≤ D1 s := le_ciSup (hbdd1 s) ω
    have e2 : ‖hNTK ω s - hstar ω‖ ^ 2 ≤ D2 s := le_ciSup (hbdd2 s) ω
    have h1 : ‖hhat ω s - hstar ω‖ ≤ ‖hhat ω s - hNTK ω s‖ + ‖hNTK ω s - hstar ω‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖hhat ω s - hNTK ω s‖ - ‖hNTK ω s - hstar ω‖)]
  have hI : ∫ s, ⨆ ω : Ωp, ‖hhat ω s - hstar ω‖ ^ 2 ∂P ≤ ∫ s, (2 * D1 s + 2 * D2 s) ∂P :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun s => Real.iSup_nonneg fun ω => sq_nonneg _)
      ((hi1.const_mul 2).add (hi2.const_mul 2)) (Filter.Eventually.of_forall h25)
  rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul, integral_const_mul] at hI
  linarith

/-- From (27) to (28) and to `R₀ + φ(δ)`: with `b² = K n^{γ}`, `α = 2r`,
`ln(6N/δ) ≤ c' d (ln n + ln(1/δ))`, `a₂ = 32 c₂² c'⁴`, `a₁ = 16K + 8D²`. -/
theorem D4_algebra {a K c₂ c' Dst n r γ δ ℓ : ℝ} {d : ℕ} (hn : 3 ≤ n) (hγ : 0 ≤ γ) (_hK : 0 ≤ K)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (_hc' : 0 ≤ c') (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ ≤ c' * d * (log n + log (1 / δ))) :
    2 * (a + (K * n ^ γ) * (4 * δ)) + 2 * (2 * c₂ ^ 2 * ℓ ^ 4 * (n ^ (-r)) ^ 2 + 2 * (n ^ (-r)) ^ 2
        + 2 * ((K * n ^ γ) + Dst ^ 2) * (2 * δ))
      ≤ (2 * a + 32 * c₂ ^ 2 * c' ^ 4 * d ^ 4 * log n ^ 4 * n ^ (-(2 * r)) + 4 * n ^ (-(2 * r)))
        + phiI1 (32 * c₂ ^ 2 * c' ^ 4 * d ^ 4) (16 * K + 8 * Dst ^ 2) (2 * r) γ n δ := by
  have hn0 : 0 < n := by linarith
  have hsq : (n ^ (-r)) ^ 2 = n ^ (-(2 * r)) := by
    rw [← rpow_natCast, ← rpow_mul hn0.le]; congr 1; push_cast; ring
  rw [hsq]
  have hnγ : 1 ≤ n ^ γ := one_le_rpow (by linarith) hγ
  have hlogn : 0 ≤ log n := log_nonneg (by linarith)
  have hl1 : 0 ≤ log (1 / δ) := log_nonneg (one_le_one_div hδ0 hδ1.le)
  have hl6 : log (1 / δ) ≤ log (6 / δ) :=
    log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hδ0.le)
  -- `ℓ⁴ ≤ 8 c'⁴ d⁴ ((ln n)⁴ + ln⁴(6/δ))`
  have hℓ4 : ℓ ^ 4 ≤ 8 * c' ^ 4 * (d : ℝ) ^ 4 * (log n ^ 4 + log (6 / δ) ^ 4) := by
    have h1 : ℓ ^ 4 ≤ (c' * d * (log n + log (1 / δ))) ^ 4 := pow_le_pow_left₀ hℓ0 hℓ 4
    have h2 := add_pow_four_le (log n) (log (1 / δ))
    have h3 : log (1 / δ) ^ 4 ≤ log (6 / δ) ^ 4 := pow_le_pow_left₀ hl1 hl6 4
    calc ℓ ^ 4 ≤ (c' * d) ^ 4 * (log n + log (1 / δ)) ^ 4 := by rw [← mul_pow]; exact h1
      _ ≤ (c' * d) ^ 4 * (8 * (log n ^ 4 + log (1 / δ) ^ 4)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ (c' * d) ^ 4 * (8 * (log n ^ 4 + log (6 / δ) ^ 4)) := by gcongr
      _ = _ := by ring
  have hnα : 0 < n ^ (-(2 * r)) := by positivity
  have hA : 4 * c₂ ^ 2 * ℓ ^ 4 * n ^ (-(2 * r))
      ≤ 4 * c₂ ^ 2 * (8 * c' ^ 4 * (d : ℝ) ^ 4 * (log n ^ 4 + log (6 / δ) ^ 4)) * n ^ (-(2 * r)) := by
    gcongr
  have hB : Dst ^ 2 * δ ≤ Dst ^ 2 * n ^ γ * δ := by
    have := mul_le_mul_of_nonneg_left hnγ (sq_nonneg Dst)
    nlinarith
  unfold phiI1
  nlinarith

/-- **Proposition D.4** (end-to-end). Everything is imposed at `δ = δ⋆` only: the data of
`prop_D4_eq28`, the covering bound `N ≤ (3 diam(Ω)/ε)^d` ([89]) with `ε = (L⋆_Ψ)⁻¹ n^{-r}`,
`L⋆_Ψ ≤ 2Gκ n λ⋆⁻¹` and `λ⋆⁻¹ ≤ c₃ n^{8/p} δ⋆^{-4/p} (ln n + ln(1/δ⋆))³` (Corollary E.10, see
`corollary_E10`). Then `δ⋆ ∈ (0,1)` and
`E sup_ω ‖ĥ_ω - h⋆_ω‖² ≤ R₀ + 27 a₂ d⁴ A (ln n)⁴ n^{-2r}` with
`R₀ = 2 c₁² m^{-1/12} ln m + a₂ d⁴ (ln n)⁴ n^{-2r} + 4 n^{-2r}`. -/
theorem prop_D4 {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {E : Type*} [PseudoMetricSpace E] {V : Type*} [NormedAddCommGroup V] {Ωp : Set E} [Nonempty Ωp]
    {hhat hNTK : E → S → V} {hstar : E → V}
    {Eh Elam : Set S} {N : ℕ} {ωk : Fin N → E} {Ek : Fin N → Set S} {LΨ linv : ℝ}
    {c₁ c₂ c₃ K Dst Dm G κ p n r γ m c' δs : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hc' : c' = (|log (3 * Dm)| + (|log (2 * G * κ * c₃)| + 4 + 8 / p) + 1) + 2)
    (hδs : δs = deltaStar (32 * c₂ ^ 2 * c' ^ 4 * d ^ 4) (16 * K + 8 * Dst ^ 2) (2 * r) (2 * γ) n)
    (hp : 2 ≤ p) (hG : 0 < G) (hκ : 0 < κ) (hc₃ : 0 < c₃) (hDm : 0 < Dm) (hc₂ : 0 < c₂)
    (hK : 0 < K) (hD : 0 ≤ Dst) (hn : 3 ≤ n) (hr0 : 0 < r) (hr1 : r ≤ 1) (hγ : 0 < γ)
    (hm1 : 1 ≤ m)
    (hαγ : (2 * r + 2 * γ) / 3 < 4 / 3)
    (hn1 : 4 * (32 * c₂ ^ 2 * c' ^ 4 * d ^ 4) * log 6 ^ 3 / (16 * K + 8 * Dst ^ 2) < n ^ (2 * r + 2 * γ))
    (hn2 : (exp 1 / ((16 * K + 8 * Dst ^ 2) / (18 * (32 * c₂ ^ 2 * c' ^ 4)))
      ^ (1 / 3 : ℝ)) ^ (1 / ((2 * r + 2 * γ) / 3)) ≤ n)
    (hEhm : MeasurableSet Eh) (hElamm : MeasurableSet Elam)
    (hEkm : ∀ k, MeasurableSet (Ek k)) (hN : 0 < N) (hωk : ∀ k, ωk k ∈ Ωp)
    (hD1m : AEStronglyMeasurable (fun s => ⨆ ω : Ωp, ‖hhat ω s - hNTK ω s‖ ^ 2) P)
    (hD2m : AEStronglyMeasurable (fun s => ⨆ ω : Ωp, ‖hNTK ω s - hstar ω‖ ^ 2) P)
    (hon : ∀ s ∈ Eh, ∀ ω ∈ Ωp,
      ‖hhat ω s - hNTK ω s‖ ^ 2 ≤ c₁ ^ 2 * (m ^ (-(1 / 12 : ℝ)) * log m))
    (hoff : ∀ s ∉ Eh, ∀ ω ∈ Ωp, hhat ω s = 0)
    (hbd : ∀ s, ∀ ω ∈ Ωp, ‖hNTK ω s‖ ^ 2 ≤ K * n ^ (2 * γ))
    (hstarb : ∀ ω ∈ Ωp, ‖hstar ω‖ ≤ Dst)
    (hLΨ0 : 0 < LΨ) (hlinv0 : 0 < linv) (hLΨ : LΨ ≤ 2 * G * κ * n * linv)
    (hlinv : linv ≤ c₃ * n ^ (8 / p) * δs ^ (-(4 / p)) * (log n + log (1 / δs)) ^ 3)
    (hcover : (N : ℝ) ≤ (3 * Dm / (LΨ⁻¹ * n ^ (-r))) ^ d)
    (hnet : ∀ ω ∈ Ωp, ∃ k, dist ω (ωk k) ≤ LΨ⁻¹ * n ^ (-r))
    (hLip : ∀ s ∈ Elam, ∀ ω ∈ Ωp, ∀ ω' ∈ Ωp,
      ‖(hNTK ω s - hstar ω) - (hNTK ω' s - hstar ω')‖ ≤ LΨ * dist ω ω')
    (hk : ∀ k, ∀ s ∈ Ek k, ‖hNTK (ωk k) s - hstar (ωk k)‖
      ≤ c₂ * log (6 * (N : ℝ) / δs) ^ 2 * n ^ (-r))
    (hPEh : P.real Ehᶜ ≤ 4 * δs) (hPEk : ∀ k, P.real (Ek k)ᶜ ≤ δs / N)
    (hPElam : P.real Elamᶜ ≤ δs) :
    let a₂ := 32 * c₂ ^ 2 * c' ^ 4
    let a₁ := 16 * K + 8 * Dst ^ 2
    let κ' := (a₁ / (18 * a₂)) ^ (1 / 3 : ℝ)
    let A := 4 * (4 / 3 : ℝ) ^ 3 + 3 * (4 / 3) ^ 4 + 12 * ((4 / 3) ^ 2 + (4 / 3) ^ 3) * |log κ'|
      + (12 * (4 / 3) + 18 * (4 / 3) ^ 2) * log κ' ^ 2 + (4 + 12 * (4 / 3)) * |log κ'| ^ 3
      + 3 * log κ' ^ 4
    0 < δs ∧ δs < 1 ∧
      ∫ s, ⨆ ω : Ωp, ‖hhat ω s - hstar ω‖ ^ 2 ∂P
        ≤ (2 * (c₁ ^ 2 * (m ^ (-(1 / 12 : ℝ)) * log m)) + a₂ * d ^ 4 * log n ^ 4 * n ^ (-(2 * r))
          + 4 * n ^ (-(2 * r))) + 27 * a₂ * d ^ 4 * A * log n ^ 4 * n ^ (-(2 * r)) := by
  intro a₂ a₁ κ' A
  have hn0 : 0 < n := by linarith
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set CΨ := |log (2 * G * κ * c₃)| + 4 + 8 / p
  have hCΨ : 0 ≤ CΨ := by
    have : 0 ≤ 8 / p := by positivity
    positivity
  have hc'0 : 0 < c' := by rw [hc']; positivity
  have ha₁ : 0 < a₁ := by positivity
  have ha₂ : 0 < a₂ := by positivity
  have hC : 0 < a₂ * (d : ℝ) ^ 4 := by positivity
  have hδpos : 0 < δs := by rw [hδs]; exact deltaStar_pos hC ha₁ hn0
  have hδlt : δs < 1 := by rw [hδs]; exact deltaStar_lt_one hC ha₁ hn0 hn1
  have hKn : 0 ≤ K * n ^ (2 * γ) := by positivity
  set b := sqrt (K * n ^ (2 * γ))
  have hb2 : b ^ 2 = K * n ^ (2 * γ) := sq_sqrt hKn
  -- the logarithmic chain
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hlogLΨ := log_LPsi_le hp hG hκ hc₃ hn hδpos hδlt hLΨ0 hlinv0 hLΨ hlinv
  have hlogN := log_N_le hd hDm hLΨ0 hn hδpos hδlt hr0.le hr1 hNpos hcover hlogLΨ
  have hlog6N := log_6N_le hd (by positivity) hn hδpos hδlt hNpos hlogN
  have hℓ0 : 0 ≤ log (6 * (N : ℝ) / δs) := by
    apply log_nonneg
    rw [le_div_iff₀ hδpos]
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hlog6N' : log (6 * (N : ℝ) / δs) ≤ c' * d * (log n + log (1 / δs)) := by
    rw [hc']; exact hlog6N
  -- (25)–(27)
  have hLε : LΨ * (LΨ⁻¹ * n ^ (-r)) = n ^ (-r) := by
    rw [← mul_assoc, mul_inv_cancel₀ hLΨ0.ne', one_mul]
  have hbd' : ∀ s, ∀ ω ∈ Ωp, ‖hNTK ω s‖ ≤ b := fun s ω hω =>
    (Real.le_sqrt (norm_nonneg _) hKn).2 (hbd s ω hω)
  have h27 := prop_D4_eq28 hEhm hElamm hN hωk hEkm
    (mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (log_nonneg hm1)))
    (sqrt_nonneg _) hD hLΨ0.le hδpos.le hD1m hD2m hon hoff hbd' hstarb hnet
    hLip hk hLε hPEh hPEk hPElam
  rw [hb2] at h27
  have halg := D4_algebra (a := c₁ ^ 2 * (m ^ (-(1 / 12 : ℝ)) * log m)) (c₂ := c₂) (d := d)
    (Dst := Dst) (r := r) (γ := 2 * γ) hn (by positivity) hK.le hδpos hδlt hc'0.le hℓ0 hlog6N'
  have hdec : (∫ s, ⨆ ω : Ωp, ‖hhat ω s - hstar ω‖ ^ 2 ∂P)
      ≤ (2 * (c₁ ^ 2 * (m ^ (-(1 / 12 : ℝ)) * log m)) + a₂ * d ^ 4 * log n ^ 4 * n ^ (-(2 * r))
          + 4 * n ^ (-(2 * r))) + phiI1 (a₂ * d ^ 4) a₁ (2 * r) (2 * γ) n δs := by
    calc _ ≤ _ := h27
      _ ≤ _ := halg
      _ = _ := by simp only [a₂, a₁]
  refine ⟨hδpos, hδlt, ?_⟩
  rw [hδs] at hdec
  exact (prop_D4_rate hd ha₁ ha₂ (by positivity) (by positivity) hαγ hn hn1 hn2
    (fun δ => ∫ s, ⨆ ω : Ωp, ‖hhat ω s - hstar ω‖ ^ 2 ∂P) hdec).2.2

/-- **Proposition D.4, final form**: with `m ≥ n^{12}(ln n)^{12}` (Lemma I.8) and `2r ≤ 1`, the
bound of `prop_D4` is `≤ C d⁴ (ln n)⁴ n^{-2r}` with `C = 48 c₁² + a₂ + 4 + 27 a₂ A`. -/
theorem prop_D4_final {Eval c₁ a₂ A n m r : ℝ} {d : ℕ} (hd : 1 ≤ d) (_ha₂ : 0 ≤ a₂) (_hA : 0 ≤ A)
    (hn : 3 ≤ n) (hr : 2 * r ≤ 1) (hm : n ^ (12 : ℝ) * log n ^ ((12 : ℝ) * 1) ≤ m)
    (hE : Eval ≤ (2 * (c₁ ^ 2 * (m ^ (-(1 / 12 : ℝ)) * log m)) + a₂ * d ^ 4 * log n ^ 4 * n ^ (-(2 * r))
          + 4 * n ^ (-(2 * r))) + 27 * a₂ * d ^ 4 * A * log n ^ 4 * n ^ (-(2 * r))) :
    Eval ≤ (48 * c₁ ^ 2 + a₂ + 4 + 27 * a₂ * A) * d ^ 4 * log n ^ 4 * n ^ (-(2 * r)) := by
  have hn0 : 0 < n := by linarith
  have hI8 := lemma_I8 (a := 12) (b := 1) hn (by norm_num) (by norm_num) le_rfl hm
  rw [rpow_one, rpow_one, rpow_one] at hI8
  have hninv : n⁻¹ ≤ n ^ (-(2 * r)) := by
    rw [← rpow_neg_one]; exact rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hlogn : 1 ≤ log n := by
    rw [le_log_iff_exp_le hn0]; exact exp_one_le_three.trans hn
  have hl4 : 1 ≤ log n ^ 4 := one_le_pow₀ hlogn
  have hd4 : (1 : ℝ) ≤ (d : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hd)
  have hna : 0 < n ^ (-(2 * r)) := by positivity
  set L := (d : ℝ) ^ 4 * log n ^ 4 * n ^ (-(2 * r))
  have hL : n ^ (-(2 * r)) ≤ L := by
    have : 1 ≤ (d : ℝ) ^ 4 * log n ^ 4 := one_le_mul_of_one_le_of_one_le hd4 hl4
    simp only [L]; nlinarith
  have hmterm : m ^ (-(1 / 12 : ℝ)) * log m ≤ 24 * n ^ (-(2 * r)) := by
    calc _ ≤ 12 * (1 + 1) * n⁻¹ := hI8
      _ ≤ 24 * n ^ (-(2 * r)) := by linarith
  have hc1 : 0 ≤ c₁ ^ 2 := sq_nonneg _
  have h1 : 2 * (c₁ ^ 2 * (m ^ (-(1 / 12 : ℝ)) * log m)) ≤ 48 * c₁ ^ 2 * L := by
    have := mul_le_mul_of_nonneg_left hmterm hc1
    nlinarith
  have h2 : 4 * n ^ (-(2 * r)) ≤ 4 * L := by linarith
  have e1 : a₂ * d ^ 4 * log n ^ 4 * n ^ (-(2 * r)) = a₂ * L := by simp only [L]; ring
  have e2 : 27 * a₂ * d ^ 4 * A * log n ^ 4 * n ^ (-(2 * r)) = 27 * a₂ * A * L := by
    simp only [L]; ring
  have e3 : (48 * c₁ ^ 2 + a₂ + 4 + 27 * a₂ * A) * d ^ 4 * log n ^ 4 * n ^ (-(2 * r))
      = (48 * c₁ ^ 2 + a₂ + 4 + 27 * a₂ * A) * L := by simp only [L]; ring
  rw [e1, e2] at hE
  rw [e3]
  nlinarith

/-- **Corollary 3.2** with the explicit rates of Proposition 3.1 (Propositions D.4 and D.5):
`e_h ≤ C₁ d⁴ (ln n_in)⁴ n_in^{-α_h}` and `e_b ≤ C₂ (ln n_out)⁴ n_out^{-α_b}`, plugged into
Theorem 2.4. -/
theorem corollary_3_2_rates {c ΔF η Kit L G D B ng eh eb avg C₁ C₂ d nin nout αh αb : ℝ}
    (hc : 0 ≤ c) (hη : 0 < η) (hL : 0 < L) (hηL : η ≤ 1 / (2 * L)) (hng : 1 ≤ ng)
    (heh : 0 ≤ eh) (heb : 0 ≤ eb)
    (hThm24 : avg ≤ c * (ΔF / (η * Kit) + 4 * G ^ 2 * (eh + eb)
      + 4 * L * G ^ 2 * η / ng * ((D + B) ^ 2 + 2 * (eh + eb))))
    (hD4 : eh ≤ C₁ * d ^ 4 * log nin ^ 4 * nin ^ (-αh))
    (hD5 : eb ≤ C₂ * log nout ^ 4 * nout ^ (-αb)) :
    avg ≤ c * (ΔF / (η * Kit) + 4 * L * G ^ 2 * η * (D + B) ^ 2 / ng
      + 8 * G ^ 2 * (C₁ * d ^ 4 * log nin ^ 4 * nin ^ (-αh) + C₂ * log nout ^ 4 * nout ^ (-αb))) :=
  corollary_3_2 hc hη hL hηL hng heh heb hThm24 ⟨hD4, hD5⟩

end BilevelNTK
