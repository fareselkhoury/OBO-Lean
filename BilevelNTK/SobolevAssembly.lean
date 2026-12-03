/-
# Corollaries G.5, G.13, Theorem G.12 (Steps 2–3) and Appendix H

The RKHS sum property [8] defines the norm of `H(k₁ + k₂)` (`sumNorm`). The results of [15],
[17], [24], [87], Rellich–Kondrachov and Mercer's theorem enter as norm equivalences
(`NormEquiv`).

Main results
* `cor_G5`: Corollary G.5 (domination absorbs a summand).
* `normEquiv_comp`, `normEquiv_of_one_sided`: composition of identifications and Equation (72).
* `const_embedding`, `theorem_G12_step3`: Step 3 of Theorem G.12.
* `L2_density_equiv`, `cor_G13`: Corollary G.13.
* `rkhs_eval_bound`, `rkhs_L2_bound`: `H ⊂ L²` with `‖f‖_{L²} ≤ κ ‖f‖_H` (Appendix H).
* `nonzero_eigen_transfer`: `T = II*` and `Σ = I*I` share the nonzero eigenvalues.
* `interp_embed`: `[H]^s ⊂ [H]^{s'}` for `s' ≤ s`.
-/
import BilevelNTK.Analytic
import Mathlib.MeasureTheory.Measure.WithDensity

open Set Real MeasureTheory

noncomputable section

namespace BilevelNTK

/-! ## Corollary G.5 -/

section G5

variable {X : Type*}

/-- Norm of `H(k₁ + k₂) = H(k₁) + H(k₂)`: `‖f‖² = inf {‖f₁‖₁² + ‖f₂‖₂² : f = f₁ + f₂}`. -/
def sumNorm (H₁ H₂ : Set (X → ℝ)) (N₁ N₂ : (X → ℝ) → ℝ) (f : X → ℝ) : ℝ :=
  sInf {r | ∃ f₁ ∈ H₁, ∃ f₂ ∈ H₂, f₁ + f₂ = f ∧ r = sqrt (N₁ f₁ ^ 2 + N₂ f₂ ^ 2)}

/-- **Corollary G.5**: if `H(k₁) ↪ H(k₂)` with constant `C`, then `H(k₁ + k₂) = H(k₂)` as sets and
`‖f‖_{H(k₁+k₂)} ≤ ‖f‖_{H(k₂)} ≤ (C + 1) ‖f‖_{H(k₁+k₂)}`. -/
theorem cor_G5 {H₁ H₂ : Set (X → ℝ)} {N₁ N₂ : (X → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (_hN₁ : ∀ f, 0 ≤ N₁ f) (hN₂ : ∀ f, 0 ≤ N₂ f)
    (hadd : ∀ f ∈ H₂, ∀ g ∈ H₂, f + g ∈ H₂)
    (htri : ∀ f ∈ H₂, ∀ g ∈ H₂, N₂ (f + g) ≤ N₂ f + N₂ g)
    (hemb : ∀ f ∈ H₁, f ∈ H₂ ∧ N₂ f ≤ C * N₁ f) (h0 : (0 : X → ℝ) ∈ H₁) (hN0 : N₁ 0 = 0)
    (f : X → ℝ) :
    (f ∈ H₂ ↔ ∃ f₁ ∈ H₁, ∃ f₂ ∈ H₂, f₁ + f₂ = f) ∧
      (f ∈ H₂ → sumNorm H₁ H₂ N₁ N₂ f ≤ N₂ f ∧ N₂ f ≤ (C + 1) * sumNorm H₁ H₂ N₁ N₂ f) := by
  constructor
  · constructor
    · intro hf; exact ⟨0, h0, f, hf, zero_add f⟩
    · rintro ⟨f₁, h₁, f₂, h₂, rfl⟩; exact hadd _ (hemb f₁ h₁).1 _ h₂
  intro hf
  constructor
  · apply csInf_le ⟨0, by rintro r ⟨_, _, _, _, _, rfl⟩; exact sqrt_nonneg _⟩
    exact ⟨0, h0, f, hf, zero_add f, by rw [hN0, sq, zero_mul, zero_add, sqrt_sq (hN₂ f)]⟩
  · have hpos : 0 < C + 1 := by linarith
    rw [← div_le_iff₀' hpos]
    unfold sumNorm
    refine le_csInf ⟨sqrt (N₁ 0 ^ 2 + N₂ f ^ 2), 0, h0, f, hf, zero_add f, rfl⟩ ?_
    rintro r ⟨f₁, h₁, f₂, h₂, rfl, rfl⟩
    rw [div_le_iff₀' hpos]
    have hf₁ := hemb f₁ h₁
    have e1 : N₁ f₁ ≤ sqrt (N₁ f₁ ^ 2 + N₂ f₂ ^ 2) :=
      (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (N₂ f₂)]))
    have e2 : N₂ f₂ ≤ sqrt (N₁ f₁ ^ 2 + N₂ f₂ ^ 2) :=
      (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (N₁ f₁)]))
    calc N₂ (f₁ + f₂) ≤ N₂ f₁ + N₂ f₂ := htri _ hf₁.1 _ h₂
      _ ≤ C * N₁ f₁ + N₂ f₂ := by linarith [hf₁.2]
      _ ≤ C * sqrt (N₁ f₁ ^ 2 + N₂ f₂ ^ 2) + sqrt (N₁ f₁ ^ 2 + N₂ f₂ ^ 2) := by
          gcongr
      _ = (C + 1) * sqrt (N₁ f₁ ^ 2 + N₂ f₂ ^ 2) := by ring

end G5

/-! ## Norm-equivalent identifications (Theorem G.12, Steps 1–2) -/

/-- `T : A → B` is a bijection with `‖T a‖ ≤ c‖a‖` and `‖a‖ ≤ c‖T a‖`. -/
def NormEquiv {A B : Type*} (T : A → B) (NA : A → ℝ) (NB : B → ℝ) (c : ℝ) : Prop :=
  Function.Bijective T ∧ ∀ a, NB (T a) ≤ c * NA a ∧ NA a ≤ c * NB (T a)

/-- Composition of identifications (used to chain `H(K₀|_{X̂}) ≅ H^τ(X̂) ≅ H^τ(X)` and the
multiplication by `q`, and in Corollary G.13). -/
theorem normEquiv_comp {A B D : Type*} {T : A → B} {S : B → D} {NA : A → ℝ} {NB : B → ℝ}
    {ND : D → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (h₁ : NormEquiv T NA NB c₁)
    (h₂ : NormEquiv S NB ND c₂) : NormEquiv (S ∘ T) NA ND (c₁ * c₂) := by
  refine ⟨h₂.1.comp h₁.1, fun a => ⟨?_, ?_⟩⟩
  · calc ND (S (T a)) ≤ c₂ * NB (T a) := (h₂.2 (T a)).1
      _ ≤ c₂ * (c₁ * NA a) := mul_le_mul_of_nonneg_left (h₁.2 a).1 hc₂
      _ = c₁ * c₂ * NA a := by ring
  · calc NA a ≤ c₁ * NB (T a) := (h₁.2 a).2
      _ ≤ c₁ * (c₂ * ND (S (T a))) := mul_le_mul_of_nonneg_left (h₂.2 (T a)).2 hc₁
      _ = c₁ * c₂ * ND ((S ∘ T) a) := by simp only [Function.comp]; ring

/-- Equation (72): two one-sided bounds (from [15, Thm 80] applied to `τ₀` and `τ₀⁻¹`) give a
two-sided equivalence with `C₁ = max(C', C'')`. -/
theorem normEquiv_of_one_sided {A B : Type*} {T : A → B} {NA : A → ℝ} {NB : B → ℝ} {C' C'' : ℝ}
    (hT : Function.Bijective T) (hNA : ∀ a, 0 ≤ NA a) (hNB : ∀ b, 0 ≤ NB b)
    (h₁ : ∀ a, NB (T a) ≤ C' * NA a) (h₂ : ∀ a, NA a ≤ C'' * NB (T a)) :
    NormEquiv T NA NB (max C' C'') :=
  ⟨hT, fun a => ⟨(h₁ a).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hNA a)),
    (h₂ a).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hNB _))⟩⟩

/-! ## Theorem G.12, Step 3 -/

/-- `‖c · 1_X‖_{H^τ} = |c| √Vol(X)` and `‖c · 1_X‖_{H(k₁)} = |c|` give the embedding constant
`√Vol(X)` of `H(k₁)` into `H^{(p+1)/2}(X)`. -/
theorem const_embedding {X : Type*} {NS N₁ : (X → ℝ) → ℝ} {vol : ℝ}
    (hS : ∀ c : ℝ, NS (fun _ => c) = |c| * sqrt vol) (h₁ : ∀ c : ℝ, N₁ (fun _ => c) = |c|)
    (c : ℝ) : NS (fun _ => c) ≤ sqrt vol * N₁ (fun _ => c) := by
  rw [hS, h₁, mul_comm]

/-- **Theorem G.12, Step 3**: `H^NTK = H(k₁) + H(k₂)` with `H(k₁) = ℝ·1_X`, `H(k₂) = H^τ(X)` as
sets with `‖·‖_{H(k₂)} ≍ ‖·‖_{H^τ}` (constant `a ≥ 1`, Steps 1–2), and `‖c1_X‖_{H^τ} = |c|√Vol`.
Then `H^NTK = H^τ(X)` with `‖f‖_{H^NTK} ≤ a ‖f‖_{H^τ}` and
`‖f‖_{H^τ} ≤ a (a √Vol + 1) ‖f‖_{H^NTK}`. -/
theorem theorem_G12_step3 {X : Type*} {HS : Set (X → ℝ)} {NS N₁ N₂ : (X → ℝ) → ℝ} {a vol : ℝ}
    (ha : 1 ≤ a) (hN₁ : ∀ f, 0 ≤ N₁ f) (hN₂ : ∀ f, 0 ≤ N₂ f)
    (hadd : ∀ f ∈ HS, ∀ g ∈ HS, f + g ∈ HS)
    (htri : ∀ f ∈ HS, ∀ g ∈ HS, N₂ (f + g) ≤ N₂ f + N₂ g)
    (hequiv : ∀ f ∈ HS, NS f ≤ a * N₂ f ∧ N₂ f ≤ a * NS f)
    (hconst : ∀ c : ℝ, (fun _ : X => c) ∈ HS)
    (hS : ∀ c : ℝ, NS (fun _ => c) = |c| * sqrt vol) (h₁ : ∀ c : ℝ, N₁ (fun _ => c) = |c|)
    (f : X → ℝ) (hf : f ∈ HS) :
    let H₁ := range fun c : ℝ => (fun _ : X => c)
    sumNorm H₁ HS N₁ N₂ f ≤ a * NS f ∧ NS f ≤ a * (a * sqrt vol + 1) * sumNorm H₁ HS N₁ N₂ f := by
  intro H₁
  have hemb : ∀ g ∈ H₁, g ∈ HS ∧ N₂ g ≤ (a * sqrt vol) * N₁ g := by
    rintro _ ⟨c, rfl⟩
    refine ⟨hconst c, ?_⟩
    calc N₂ (fun _ => c) ≤ a * NS (fun _ => c) := (hequiv _ (hconst c)).2
      _ ≤ a * (sqrt vol * N₁ (fun _ => c)) :=
          mul_le_mul_of_nonneg_left (const_embedding hS h₁ c) (by linarith)
      _ = a * sqrt vol * N₁ (fun _ => c) := by ring
  have h0 : (0 : X → ℝ) ∈ H₁ := ⟨0, rfl⟩
  have hN0 : N₁ 0 = 0 := by
    have := h₁ 0; rw [abs_zero] at this; exact this
  obtain ⟨-, h5⟩ := cor_G5 (by positivity) hN₁ hN₂ hadd htri hemb h0 hN0 f
  obtain ⟨hle, hge⟩ := h5 hf
  obtain ⟨e1, e2⟩ := hequiv f hf
  constructor
  · exact hle.trans e2
  · calc NS f ≤ a * N₂ f := e1
      _ ≤ a * ((a * sqrt vol + 1) * sumNorm H₁ HS N₁ N₂ f) :=
          mul_le_mul_of_nonneg_left hge (by linarith)
      _ = _ := by ring

/-! ## Corollary G.13 -/

/-- `L²(X, dx) ≅ L²(X, μ)` when `dμ = f_μ dx` with `c_μ ≤ f_μ ≤ M_μ`:
`c_μ ∫ g² dx ≤ ∫ g² dμ ≤ M_μ ∫ g² dx`. -/
theorem L2_density_equiv {α : Type*} [MeasurableSpace α] {ν : Measure α} {fμ : α → NNReal}
    (hfμ : Measurable fμ) {cμ Mμ : ℝ} (hlo : ∀ x, cμ ≤ fμ x) (hhi : ∀ x, (fμ x : ℝ) ≤ Mμ)
    {g : α → ℝ} (hg : Integrable (fun x => g x ^ 2) ν) :
    cμ * ∫ x, g x ^ 2 ∂ν ≤ ∫ x, g x ^ 2 ∂(ν.withDensity fun x => (fμ x : ENNReal))
      ∧ ∫ x, g x ^ 2 ∂(ν.withDensity fun x => (fμ x : ENNReal)) ≤ Mμ * ∫ x, g x ^ 2 ∂ν := by
  rw [integral_withDensity_eq_integral_smul hfμ]
  simp only [NNReal.smul_def, smul_eq_mul]
  have hint : Integrable (fun x => (fμ x : ℝ) * g x ^ 2) ν := by
    refine Integrable.mono' (hg.const_mul Mμ) ((hfμ.coe_nnreal_real.aestronglyMeasurable).mul
      hg.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hhi x) (sq_nonneg _)
  constructor
  · rw [← integral_const_mul]
    exact integral_mono (hg.const_mul cμ) hint fun x =>
      mul_le_mul_of_nonneg_right (hlo x) (sq_nonneg _)
  · rw [← integral_const_mul]
    exact integral_mono hint (hg.const_mul Mμ) fun x =>
      mul_le_mul_of_nonneg_right (hhi x) (sq_nonneg _)

/-- **Corollary G.13** (interior case): the chain
`[H^NTK]^s ≅ (L², H^NTK)_{s,2}` ([87, Thm 4.6]) `≅ (L², H^{(p+1)/2})_{s,2}` ([24, Lemma H.5] and
Theorem G.12) `≅ (H⁰, H^{(p+1)/2})_{s,2}` ([24, Lemma H.6] and `L2_density_equiv`)
`= H^{s(p+1)/2}` ([17, Thm 6.4.5]) composes into a single identification. -/
theorem cor_G13 {A₁ A₂ A₃ A₄ A₅ : Type*} {N₁ : A₁ → ℝ} {N₂ : A₂ → ℝ} {N₃ : A₃ → ℝ}
    {N₄ : A₄ → ℝ} {N₅ : A₅ → ℝ} {T₁ : A₁ → A₂} {T₂ : A₂ → A₃} {T₃ : A₃ → A₄} {T₄ : A₄ → A₅}
    {c₁ c₂ c₃ c₄ : ℝ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃) (h₄ : 0 ≤ c₄)
    (e₁ : NormEquiv T₁ N₁ N₂ c₁) (e₂ : NormEquiv T₂ N₂ N₃ c₂) (e₃ : NormEquiv T₃ N₃ N₄ c₃)
    (e₄ : NormEquiv T₄ N₄ N₅ c₄) :
    NormEquiv (T₄ ∘ T₃ ∘ T₂ ∘ T₁) N₁ N₅ (c₁ * c₂ * c₃ * c₄) := by
  have := normEquiv_comp (by positivity) h₄
    (normEquiv_comp (by positivity) h₃ (normEquiv_comp h₁ h₂ e₁ e₂) e₃) e₄
  simpa [Function.comp_assoc] using this

/-! ## Appendix H -/

section H

open scoped RealInnerProductSpace

variable {𝒳 H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `|f(x)| = |⟨f, K(x,·)⟩| ≤ ‖f‖ √K(x,x) ≤ κ ‖f‖` (reproducing property + Cauchy–Schwarz). -/
theorem rkhs_eval_bound {kx : 𝒳 → H} {κ : ℝ} (hκ : ∀ x, ‖kx x‖ ^ 2 ≤ κ ^ 2) (hκ0 : 0 ≤ κ)
    (f : H) (x : 𝒳) : |⟪f, kx x⟫| ≤ κ * ‖f‖ := by
  have h1 : ‖kx x‖ ≤ κ := by
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hκ0 two_ne_zero).1 (hκ x)
  calc |⟪f, kx x⟫| ≤ ‖f‖ * ‖kx x‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖f‖ * κ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = κ * ‖f‖ := mul_comm _ _

/-- `H ⊂ L²(X)` with `‖f‖²_{L²} ≤ κ² ‖f‖²_H`. -/
theorem rkhs_L2_bound [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {kx : 𝒳 → H} {κ : ℝ} (hκ : ∀ x, ‖kx x‖ ^ 2 ≤ κ ^ 2) (hκ0 : 0 ≤ κ) (f : H) :
    ∫ x, ⟪f, kx x⟫ ^ 2 ∂μ ≤ κ ^ 2 * ‖f‖ ^ 2 := by
  have hpt : ∀ x, ⟪f, kx x⟫ ^ 2 ≤ κ ^ 2 * ‖f‖ ^ 2 := by
    intro x
    have := rkhs_eval_bound hκ hκ0 f x
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  calc ∫ x, ⟪f, kx x⟫ ^ 2 ∂μ ≤ ∫ _x, κ ^ 2 * ‖f‖ ^ 2 ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall hpt)
    _ = κ ^ 2 * ‖f‖ ^ 2 := by simp

/-- `T = II*` and `Σ = I*I` have the same nonzero eigenvalues: if `I*I v = λv` with `λ ≠ 0`,
`v ≠ 0`, then `Iv ≠ 0` and `II*(Iv) = λ(Iv)`. -/
theorem nonzero_eigen_transfer {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (I : E →ₗ[ℝ] F) (J : F →ₗ[ℝ] E) {l : ℝ} (hl : l ≠ 0) {v : E} (hv : v ≠ 0)
    (h : J (I v) = l • v) : I v ≠ 0 ∧ I (J (I v)) = l • I v := by
  refine ⟨fun h0 => ?_, by rw [h, map_smul]⟩
  rw [h0, map_zero] at h
  exact hv (smul_eq_zero.1 h.symm |>.resolve_left hl)

/-- `[H]^s ⊂ [H]^{s'}` for `s' ≤ s`: `Σ a_i λ_i^{s/2} e_i = Σ b_i λ_i^{s'/2} e_i` with
`b_i = a_i λ_i^{(s-s')/2}` and `Σ b_i² ≤ λ₁^{s-s'} Σ a_i²`. -/
theorem interp_embed {a lam : ℕ → ℝ} {s s' : ℝ} (hss : s' ≤ s) (hlam0 : ∀ i, 0 < lam i)
    (hlam : Antitone lam) (ha : Summable fun i => a i ^ 2) :
    (∀ i, a i * lam i ^ ((s - s') / 2) * lam i ^ (s' / 2) = a i * lam i ^ (s / 2)) ∧
      Summable (fun i => (a i * lam i ^ ((s - s') / 2)) ^ 2) ∧
      ∑' i, (a i * lam i ^ ((s - s') / 2)) ^ 2 ≤ lam 0 ^ (s - s') * ∑' i, a i ^ 2 := by
  have hterm : ∀ i, (a i * lam i ^ ((s - s') / 2)) ^ 2 ≤ lam 0 ^ (s - s') * a i ^ 2 := by
    intro i
    rw [mul_pow, ← rpow_natCast (lam i ^ _), ← rpow_mul (hlam0 i).le, mul_comm (lam 0 ^ _)]
    push_cast
    rw [show (s - s') / 2 * 2 = s - s' by ring]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow (hlam0 i).le (hlam (Nat.zero_le i)) (by linarith)) (sq_nonneg _)
  have hS : Summable fun i => lam 0 ^ (s - s') * a i ^ 2 := ha.mul_left _
  have hS' := Summable.of_nonneg_of_le (fun i => sq_nonneg _) hterm hS
  refine ⟨fun i => ?_, hS', ?_⟩
  · rw [mul_assoc, ← rpow_add (hlam0 i)]; congr 2; ring
  · rw [← tsum_mul_left]; exact Summable.tsum_le_tsum hterm hS' hS

end H

end BilevelNTK
