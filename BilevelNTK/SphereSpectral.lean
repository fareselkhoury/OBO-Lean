/-
# Corollary G.9 and Lemmas G.10, G.11: parity gap and hemisphere lemma

As in Appendix G.2, `L²(S^p) = ⨁_k Y_k` and functions on the sphere are handled through their
spherical-harmonic components `f : ∀ k, Y k`, with the spectral Sobolev norm
`Σ_k (1 + k)^{2τ} ‖f_k‖²` (`sobSq`), the RKHS norm `Σ_k ‖f_k‖²/μ_k` of a dot-product kernel with
Mercer eigenvalues `μ_k` (`hkSq`), and the subspace `E` without odd components of degree `≥ 3`
(`InE`). The spaces on `V ⊂ S^p` are defined by restriction (`normSobV`, `normHKV`). The
eigenvalue facts of [18, Prop. 5], the extension operator of [85] and the multiplier property of
[88] are hypotheses.

Main results
* `mu_two_sided`: `c(1 + k)^{p+1} ≤ μ_k⁻¹ ≤ C(1 + k)^{p+1}` on `{1} ∪ 2ℕ`.
* `cor_G9_sub`, `cor_G9_sup`, `cor_G9_proper`: Corollary G.9,
  `H(K₀) ≅ E ∩ H^{(p+1)/2}(S^p) ⊊ H^{(p+1)/2}(S^p)`.
* `eval_neg_of_isHomogeneous`, `lemma_G10`: Lemma G.10 (a homogeneous polynomial of degree `k`
  satisfies `P(-y) = (-1)^k P(y)`; the antipodal map preserves every Sobolev norm).
* `lemma_G11_sub`, `lemma_G11_sup`: Lemma G.11.
-/
import BilevelNTK.Analytic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open Set Real Filter Topology

noncomputable section

namespace BilevelNTK

/-! ## Two-sided bounds on the Mercer eigenvalues -/

/-- `{1} ∪ 2ℕ` is exactly the complement of the odd integers `≥ 3`. -/
theorem good_iff (k : ℕ) : (k = 1 ∨ Even k) ↔ ¬ (Odd k ∧ 3 ≤ k) := by
  constructor
  · rintro (rfl | h) ⟨ho, h3⟩
    · omega
    · exact (Nat.not_even_iff_odd.2 ho) h
  · intro h
    rcases Nat.even_or_odd k with he | ho
    · exact Or.inr he
    · left
      obtain ⟨m, rfl⟩ := ho
      by_contra h1
      exact h ⟨⟨m, rfl⟩, by omega⟩

open Classical in
/-- From `μ_k k^{p+1} → C > 0` along `{1} ∪ 2ℕ` and `μ_k > 0` there, there are `c, C' > 0` with
`c(1+k)^{p+1} ≤ μ_k⁻¹ ≤ C'(1+k)^{p+1}` on `{1} ∪ 2ℕ` (proof of Corollary G.9). -/
theorem mu_two_sided {μ : ℕ → ℝ} {e C : ℝ} (he : 0 < e) (hC : 0 < C)
    (hpos : ∀ k : ℕ, (k = 1 ∨ Even k) → 0 < μ k)
    (hasym : ∀ η > 0, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → (k = 1 ∨ Even k) → |μ k * (k : ℝ) ^ e - C| < η) :
    ∃ c C', 0 < c ∧ 0 < C' ∧ ∀ k : ℕ, (k = 1 ∨ Even k) →
      c * (1 + (k : ℝ)) ^ e ≤ (μ k)⁻¹ ∧ (μ k)⁻¹ ≤ C' * (1 + (k : ℝ)) ^ e := by
  obtain ⟨K, hK₀⟩ := hasym (C / 2) (by positivity)
  have hK : ∀ k : ℕ, K ≤ k → (k = 1 ∨ Even k) → μ k * (k : ℝ) ^ e ∈ Ioo (C / 2) (2 * C) := by
    intro k hk hg
    have := abs_lt.1 (hK₀ k hk hg)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  set K' := max K 1
  -- the finitely many indices below `K'`
  set Sf := (Finset.range K').filter fun k => k = 1 ∨ Even k
  have hSf : Sf.Nonempty := ⟨0, by simp [Sf, K']⟩
  set r : ℕ → ℝ := fun k => (μ k)⁻¹ / (1 + (k : ℝ)) ^ e
  have hr : ∀ k ∈ Sf, 0 < r k := by
    intro k hk
    simp only [Sf, Finset.mem_filter] at hk
    have := hpos k hk.2
    simp only [r]; positivity
  set m₁ := Sf.inf' hSf r
  set M₁ := Sf.sup' hSf r
  have hm₁ : 0 < m₁ := (Finset.lt_inf'_iff hSf).2 hr
  have h0S : 0 ∈ Sf := by simp [Sf, K']
  have hM₁ : 0 < M₁ := lt_of_lt_of_le hm₁ ((Finset.inf'_le _ h0S).trans (Finset.le_sup' _ h0S))
  set c := min m₁ (1 / (2 ^ e * (2 * C)))
  set C' := max M₁ (2 / C)
  refine ⟨c, C', lt_min hm₁ (by positivity), lt_max_of_lt_left hM₁, fun k hk => ?_⟩
  have h1k : (0 : ℝ) < 1 + k := by positivity
  have hpe : 0 < (1 + (k : ℝ)) ^ e := rpow_pos_of_pos h1k e
  by_cases hkK : k < K'
  · have hkS : k ∈ Sf := by simp [Sf, hkK, hk]
    have hlo : m₁ ≤ r k := Finset.inf'_le _ hkS
    have hhi : r k ≤ M₁ := Finset.le_sup' _ hkS
    have hrk : (μ k)⁻¹ = r k * (1 + (k : ℝ)) ^ e := by
      simp only [r]; field_simp
    rw [hrk]
    constructor
    · exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hlo) hpe.le
    · exact mul_le_mul_of_nonneg_right (hhi.trans (le_max_left _ _)) hpe.le
  · push_neg at hkK
    have hkK1 : K ≤ k := le_trans (le_max_left _ _) hkK
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (le_max_right _ _) hkK
    obtain ⟨hlo, hhi⟩ := hK k hkK1 hk
    have hke : 0 < (k : ℝ) ^ e := rpow_pos_of_pos (by linarith) e
    have hμ : 0 < μ k := by
      have : 0 < μ k * (k : ℝ) ^ e := lt_trans (by positivity) hlo
      exact pos_of_mul_pos_left this hke.le
    have hinv : (μ k)⁻¹ = (k : ℝ) ^ e / (μ k * (k : ℝ) ^ e) := by field_simp
    have hk_le : (k : ℝ) ^ e ≤ (1 + k) ^ e := rpow_le_rpow (by linarith) (by linarith) he.le
    have hk_ge : (1 + (k : ℝ)) ^ e ≤ 2 ^ e * (k : ℝ) ^ e := by
      rw [← mul_rpow (by norm_num) (by linarith)]
      exact rpow_le_rpow (by linarith) (by linarith) he.le
    constructor
    · calc c * (1 + (k : ℝ)) ^ e ≤ 1 / (2 ^ e * (2 * C)) * (2 ^ e * (k : ℝ) ^ e) :=
            mul_le_mul (min_le_right _ _) hk_ge hpe.le (by positivity)
        _ = (k : ℝ) ^ e / (2 * C) := by field_simp
        _ ≤ (k : ℝ) ^ e / (μ k * (k : ℝ) ^ e) :=
            div_le_div_of_nonneg_left hke.le (by positivity) hhi.le
        _ = (μ k)⁻¹ := hinv.symm
    · calc (μ k)⁻¹ = (k : ℝ) ^ e / (μ k * (k : ℝ) ^ e) := hinv
        _ ≤ (k : ℝ) ^ e / (C / 2) := div_le_div_of_nonneg_left hke.le (by positivity) hlo.le
        _ = 2 / C * (k : ℝ) ^ e := by field_simp
        _ ≤ C' * (1 + (k : ℝ)) ^ e := mul_le_mul (le_max_right _ _) hk_le hke.le
            (lt_max_of_lt_left hM₁).le

/-! ## The spectral model -/

section Spectral

variable {Y : ℕ → Type*} [∀ k : ℕ, NormedAddCommGroup (Y k)] [∀ k : ℕ, NormedSpace ℝ (Y k)]

/-- `f ∈ H^τ(S^p)` (spectral definition, `e = 2τ`). -/
def MemSob (e : ℝ) (f : ∀ k : ℕ, Y k) : Prop := Summable fun k : ℕ => (1 + (k : ℝ)) ^ e * ‖f k‖ ^ 2

/-- `‖f‖²_{H^τ(S^p)}`. -/
def sobSq (e : ℝ) (f : ∀ k : ℕ, Y k) : ℝ := ∑' k : ℕ, (1 + (k : ℝ)) ^ e * ‖f k‖ ^ 2

/-- `f ∈ H(κ)` for a dot-product kernel with Mercer eigenvalues `μ`. -/
def MemHK (μ : ℕ → ℝ) (f : ∀ k : ℕ, Y k) : Prop :=
  (∀ k : ℕ, μ k = 0 → f k = 0) ∧ Summable fun k => ‖f k‖ ^ 2 / μ k

/-- `‖f‖²_{H(κ)}`. -/
def hkSq (μ : ℕ → ℝ) (f : ∀ k : ℕ, Y k) : ℝ := ∑' k, ‖f k‖ ^ 2 / μ k

/-- `f ∈ E = ⨁_{k even} Y_k ⊕ Y₁`. -/
def InE (f : ∀ k : ℕ, Y k) : Prop := ∀ k : ℕ, Odd k → 3 ≤ k → f k = 0

omit [(k : ℕ) → NormedSpace ℝ (Y k)] in
/-- **Corollary G.9 (⊆)**: `H(K₀) ⊂ E ∩ H^{(p+1)/2}(S^p)` with `‖f‖²_{H^τ} ≤ c⁻¹ ‖f‖²_{H(K₀)}`. -/
theorem cor_G9_sub {μ : ℕ → ℝ} {e c : ℝ} (hc : 0 < c)
    (hzero : ∀ k : ℕ, Odd k → 3 ≤ k → μ k = 0)
    (hlow : ∀ k : ℕ, (k = 1 ∨ Even k) → c * (1 + (k : ℝ)) ^ e ≤ (μ k)⁻¹)
    {f : ∀ k : ℕ, Y k} (hf : MemHK μ f) :
    InE f ∧ MemSob e f ∧ sobSq e f ≤ c⁻¹ * hkSq μ f := by
  have hE : InE f := fun k ho h3 => hf.1 k (hzero k ho h3)
  have hterm : ∀ k : ℕ, (1 + (k : ℝ)) ^ e * ‖f k‖ ^ 2 ≤ c⁻¹ * (‖f k‖ ^ 2 / μ k) := by
    intro k
    by_cases hk : k = 1 ∨ Even k
    · have h := hlow k hk
      have h' : (1 + (k : ℝ)) ^ e ≤ c⁻¹ * (μ k)⁻¹ := by
        rw [le_inv_mul_iff₀ hc]; exact h
      calc (1 + (k : ℝ)) ^ e * ‖f k‖ ^ 2 ≤ c⁻¹ * (μ k)⁻¹ * ‖f k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h' (sq_nonneg _)
        _ = c⁻¹ * (‖f k‖ ^ 2 / μ k) := by ring
    · rw [good_iff, not_not] at hk
      rw [hE k hk.1 hk.2]; simp
  have hnn : ∀ k : ℕ, 0 ≤ (1 + (k : ℝ)) ^ e * ‖f k‖ ^ 2 := fun k => by positivity
  have hsum : Summable fun k => c⁻¹ * (‖f k‖ ^ 2 / μ k) := hf.2.mul_left _
  refine ⟨hE, Summable.of_nonneg_of_le hnn hterm hsum, ?_⟩
  unfold sobSq hkSq
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le hnn hterm hsum) hsum

omit [(k : ℕ) → NormedSpace ℝ (Y k)] in
/-- **Corollary G.9 (⊇)**: `E ∩ H^{(p+1)/2}(S^p) ⊂ H(K₀)` with `‖f‖²_{H(K₀)} ≤ C' ‖f‖²_{H^τ}`. -/
theorem cor_G9_sup {μ : ℕ → ℝ} {e C' : ℝ}
    (hpos : ∀ k : ℕ, (k = 1 ∨ Even k) → 0 < μ k)
    (hup : ∀ k : ℕ, (k = 1 ∨ Even k) → (μ k)⁻¹ ≤ C' * (1 + (k : ℝ)) ^ e)
    {f : ∀ k : ℕ, Y k} (hE : InE f) (hf : MemSob e f) :
    MemHK μ f ∧ hkSq μ f ≤ C' * sobSq e f := by
  have hterm : ∀ k : ℕ, ‖f k‖ ^ 2 / μ k ≤ C' * ((1 + (k : ℝ)) ^ e * ‖f k‖ ^ 2) := by
    intro k
    by_cases hk : k = 1 ∨ Even k
    · rw [div_eq_inv_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hup k hk) (sq_nonneg _)
    · rw [good_iff, not_not] at hk
      rw [hE k hk.1 hk.2]; simp
  have hnn : ∀ k : ℕ, 0 ≤ ‖f k‖ ^ 2 / μ k := by
    intro k
    by_cases hk : k = 1 ∨ Even k
    · exact div_nonneg (sq_nonneg _) (hpos k hk).le
    · rw [good_iff, not_not] at hk; rw [hE k hk.1 hk.2]; simp
  have hsum : Summable fun k : ℕ => C' * ((1 + (k : ℝ)) ^ e * ‖f k‖ ^ 2) := hf.mul_left _
  have hS : Summable fun k => ‖f k‖ ^ 2 / μ k := Summable.of_nonneg_of_le hnn hterm hsum
  refine ⟨⟨fun k hk0 => ?_, hS⟩, ?_⟩
  · by_cases hk : k = 1 ∨ Even k
    · exact absurd hk0 (hpos k hk).ne'
    · rw [good_iff, not_not] at hk; exact hE k hk.1 hk.2
  · unfold sobSq hkSq
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum hterm hS hsum

omit [(k : ℕ) → NormedSpace ℝ (Y k)] in
/-- **Corollary G.9 (properness)**: a nonzero degree-3 harmonic lies in every `H^τ(S^p)` but not
in `H(K₀)`, so `H(K₀) ⊊ H^{(p+1)/2}(S^p)`. -/
theorem cor_G9_proper {μ : ℕ → ℝ} (e : ℝ) (hzero : μ 3 = 0) {y : Y 3} (hy : y ≠ 0) :
    ∃ f : ∀ k : ℕ, Y k, MemSob e f ∧ ¬ MemHK μ f := by
  refine ⟨Pi.single 3 y, ?_, fun h => hy ?_⟩
  · unfold MemSob
    apply summable_of_ne_finset_zero (s := {3})
    intro k hk
    rw [Finset.mem_singleton] at hk
    rw [Pi.single_eq_of_ne hk]; simp
  · have := h.1 3 hzero
    rwa [Pi.single_eq_same] at this

/-! ## Lemma G.10 -/

/-- **Lemma G.10, pointwise**: a homogeneous polynomial of degree `k` satisfies
`P(-y) = (-1)^k P(y)`; spherical harmonics of degree `k` are restrictions of such polynomials. -/
theorem eval_neg_of_isHomogeneous {σ : Type*} {P : MvPolynomial σ ℝ} {k : ℕ}
    (hP : P.IsHomogeneous k) (x : σ → ℝ) :
    MvPolynomial.eval (-x) P = (-1) ^ k * MvPolynomial.eval x P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i ∈ d.support, d i = k := by
    have := hP (MvPolynomial.mem_support_iff.mp hd)
    rw [← this, Finsupp.weight_apply, Finsupp.sum]
    simp
  have : ∏ i ∈ d.support, (-x) i ^ d i = (-1) ^ k * ∏ i ∈ d.support, x i ^ d i := by
    rw [Finset.prod_congr rfl (fun i _ => by rw [Pi.neg_apply, neg_pow]),
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [this]; ring

/-- Composition with the antipodal map `a(y) = -y`, acting on components (Lemma G.10). -/
def antip (f : ∀ k : ℕ, Y k) : ∀ k : ℕ, Y k := fun k => ((-1 : ℝ) ^ k) • f k

theorem norm_antip (f : ∀ k : ℕ, Y k) (k : ℕ) : ‖antip f k‖ = ‖f k‖ := by
  simp [antip, norm_smul]

/-- **Lemma G.10**: `‖h ∘ a‖_{H^τ} = ‖h‖_{H^τ}` and `h ∘ a ∈ H^τ ⇔ h ∈ H^τ`. -/
theorem lemma_G10 (e : ℝ) (f : ∀ k : ℕ, Y k) :
    sobSq e (antip f) = sobSq e f ∧ (MemSob e (antip f) ↔ MemSob e f) := by
  refine ⟨by simp only [sobSq, norm_antip], by simp only [MemSob, norm_antip]⟩

/-! ## Lemma G.11 -/

variable {p : ℕ}

/-- `H^τ`-norm and `H(κ)`-norm. -/
def sobNorm (e : ℝ) (f : ∀ k : ℕ, Y k) : ℝ := sqrt (sobSq e f)
def hkNorm (μ : ℕ → ℝ) (f : ∀ k : ℕ, Y k) : ℝ := sqrt (hkSq μ f)

/-- The restriction `F|_V`. -/
def resV (ev : (∀ k : ℕ, Y k) → (Fin (p + 1) → ℝ) → ℝ) (V : Set (Fin (p + 1) → ℝ)) (F : ∀ k : ℕ, Y k) :
    V → ℝ := fun y => ev F y

/-- `‖g‖_{H^τ(V)} = inf {‖U‖_{H^τ(S^p)} : U|_V = g}`. -/
def normSobV (ev : (∀ k : ℕ, Y k) → (Fin (p + 1) → ℝ) → ℝ) (V : Set (Fin (p + 1) → ℝ)) (e : ℝ)
    (g : V → ℝ) : ℝ :=
  sInf (sobNorm e '' {U | MemSob e U ∧ resV ev V U = g})

/-- `‖g‖_{H(K₀|_V)} = inf {‖F‖_{H(K₀)} : F|_V = g}` (restriction property of RKHSs). -/
def normHKV (ev : (∀ k : ℕ, Y k) → (Fin (p + 1) → ℝ) → ℝ) (V : Set (Fin (p + 1) → ℝ)) (μ : ℕ → ℝ)
    (g : V → ℝ) : ℝ :=
  sInf (hkNorm μ '' {F | MemHK μ F ∧ resV ev V F = g})

omit [(k : ℕ) → NormedSpace ℝ (Y k)] in
/-- **Lemma G.11 (⊆)**: `H(K₀|_V) ⊂ H^{(p+1)/2}(V)` with `‖g‖_{H^τ(V)} ≤ c^{-1/2} ‖g‖_{H(K₀|_V)}`. -/
theorem lemma_G11_sub {ev : (∀ k : ℕ, Y k) → (Fin (p + 1) → ℝ) → ℝ} {V : Set (Fin (p + 1) → ℝ)}
    {μ : ℕ → ℝ} {e c : ℝ} (hc : 0 < c) (hzero : ∀ k : ℕ, Odd k → 3 ≤ k → μ k = 0)
    (hlow : ∀ k : ℕ, (k = 1 ∨ Even k) → c * (1 + (k : ℝ)) ^ e ≤ (μ k)⁻¹)
    {g : V → ℝ} (hg : ∃ F, MemHK μ F ∧ resV ev V F = g) :
    (∃ U, MemSob e U ∧ resV ev V U = g) ∧
      normSobV ev V e g ≤ sqrt c⁻¹ * normHKV ev V μ g := by
  obtain ⟨F₀, hF₀, hres₀⟩ := hg
  have key : ∀ F, MemHK μ F → resV ev V F = g → normSobV ev V e g ≤ sqrt c⁻¹ * hkNorm μ F := by
    intro F hF hres
    obtain ⟨_, hS, hle⟩ := cor_G9_sub hc hzero hlow hF
    calc normSobV ev V e g ≤ sobNorm e F :=
          csInf_le ⟨0, by rintro _ ⟨U, _, rfl⟩; exact sqrt_nonneg _⟩ ⟨F, ⟨hS, hres⟩, rfl⟩
      _ ≤ sqrt (c⁻¹ * hkSq μ F) := sqrt_le_sqrt hle
      _ = sqrt c⁻¹ * hkNorm μ F := by rw [sqrt_mul (inv_nonneg.2 hc.le)]; rfl
  refine ⟨⟨F₀, (cor_G9_sub hc hzero hlow hF₀).2.1, hres₀⟩, ?_⟩
  have hs : 0 < sqrt c⁻¹ := sqrt_pos.2 (inv_pos.2 hc)
  rw [← div_le_iff₀' hs]
  unfold normHKV
  refine le_csInf ⟨hkNorm μ F₀, ⟨F₀, ⟨hF₀, hres₀⟩, rfl⟩⟩ ?_
  rintro _ ⟨F, ⟨hF, hres⟩, rfl⟩
  rw [div_le_iff₀' hs]; exact key F hF hres

/-- **Lemma G.11 (⊇)**: `H^{(p+1)/2}(V) ⊂ H(K₀|_V)` with
`‖g‖_{H(K₀|_V)} ≤ 2 √C' C₃ C₂ ‖g‖_{H^τ(V)}`, for `V` inside the open upper hemisphere. The
bounded extension operator ([85, Ch. VI, Thm 5]) and the multiplier `χ` with `χ ≡ 1` on `V`,
`supp χ ⊂ S^p_+` ([88, §4.2] and Lemma G.7) are the hypotheses `hExt`, `hMul`; `ev` is additive and
`ev (h ∘ a) y = ev h (-y)` (Lemma G.10). -/
theorem lemma_G11_sup {ev : (∀ k : ℕ, Y k) → (Fin (p + 1) → ℝ) → ℝ} {V : Set (Fin (p + 1) → ℝ)}
    {μ : ℕ → ℝ} {e C' C₂ C₃ : ℝ} (hC' : 0 ≤ C') (hC₃ : 0 ≤ C₃)
    (hpos : ∀ k : ℕ, (k = 1 ∨ Even k) → 0 < μ k)
    (hup : ∀ k : ℕ, (k = 1 ∨ Even k) → (μ k)⁻¹ ≤ C' * (1 + (k : ℝ)) ^ e)
    (hV : ∀ y ∈ V, 0 < y (Fin.last p))
    (hev_add : ∀ F G y, ev (F + G) y = ev F y + ev G y)
    (hev_antip : ∀ F y, ev (antip F) y = ev F (-y))
    (hExt : ∀ g : V → ℝ, (∃ U, MemSob e U ∧ resV ev V U = g) →
      ∃ G, MemSob e G ∧ resV ev V G = g ∧ sobNorm e G ≤ C₂ * normSobV ev V e g)
    (M : (∀ k : ℕ, Y k) → ∀ k : ℕ, Y k)
    (hMul : ∀ G, MemSob e G → MemSob e (M G) ∧ sobNorm e (M G) ≤ C₃ * sobNorm e G ∧
      (∀ y ∈ V, ev (M G) y = ev G y) ∧ (∀ y : Fin (p + 1) → ℝ, y (Fin.last p) ≤ 0 → ev (M G) y = 0))
    {g : V → ℝ} (hg : ∃ U, MemSob e U ∧ resV ev V U = g) :
    (∃ F, MemHK μ F ∧ resV ev V F = g) ∧
      normHKV ev V μ g ≤ 2 * sqrt C' * C₃ * C₂ * normSobV ev V e g := by
  obtain ⟨G₀, hG₀, hresG₀, hnG₀⟩ := hExt g hg
  obtain ⟨hG, hnG, hGV, hGsupp⟩ := hMul G₀ hG₀
  set G := M G₀
  set F := G + antip G
  -- (i) `F|_V = g`
  have hres : resV ev V F = g := by
    funext ⟨y, hy⟩
    simp only [resV, F, hev_add, hev_antip]
    have : ev G (-y) = 0 := hGsupp _ (by simp only [Pi.neg_apply]; linarith [hV y hy])
    rw [this, add_zero, hGV y hy]
    exact congrFun hresG₀ ⟨y, hy⟩
  -- (iii) no odd components
  have hE : InE F := by
    intro k ho _
    simp only [F, antip, Pi.add_apply, ho.neg_one_pow, neg_one_smul, add_neg_cancel]
  -- (ii) `‖F‖² ≤ 4‖G‖²`
  have hterm : ∀ k : ℕ, (1 + (k : ℝ)) ^ e * ‖F k‖ ^ 2 ≤ 4 * ((1 + (k : ℝ)) ^ e * ‖G k‖ ^ 2) := by
    intro k
    have h1 : ‖F k‖ ≤ 2 * ‖G k‖ := by
      calc ‖F k‖ ≤ ‖G k‖ + ‖antip G k‖ := norm_add_le _ _
        _ = 2 * ‖G k‖ := by rw [norm_antip]; ring
    have h2 : ‖F k‖ ^ 2 ≤ 4 * ‖G k‖ ^ 2 := by nlinarith [norm_nonneg (F k)]
    have : 0 ≤ (1 + (k : ℝ)) ^ e := by positivity
    nlinarith
  have hsum : Summable fun k : ℕ => 4 * ((1 + (k : ℝ)) ^ e * ‖G k‖ ^ 2) := hG.mul_left _
  have hF : MemSob e F := Summable.of_nonneg_of_le (fun k => by positivity) hterm hsum
  have hFsq : sobSq e F ≤ 4 * sobSq e G := by
    unfold sobSq; rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum hterm hF hsum
  obtain ⟨hFK, hFKsq⟩ := cor_G9_sup hpos hup hE hF
  refine ⟨⟨F, hFK, hres⟩, ?_⟩
  have hnormF : hkNorm μ F ≤ 2 * sqrt C' * sobNorm e G := by
    have : hkSq μ F ≤ C' * (4 * sobSq e G) :=
      hFKsq.trans (mul_le_mul_of_nonneg_left hFsq hC')
    calc hkNorm μ F ≤ sqrt (C' * (4 * sobSq e G)) := sqrt_le_sqrt this
      _ = 2 * sqrt C' * sobNorm e G := by
          rw [sqrt_mul hC', sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            sqrt_sq (by norm_num)]; unfold sobNorm; ring
  calc normHKV ev V μ g ≤ hkNorm μ F :=
        csInf_le ⟨0, by rintro _ ⟨U, _, rfl⟩; exact sqrt_nonneg _⟩ ⟨F, ⟨hFK, hres⟩, rfl⟩
    _ ≤ 2 * sqrt C' * sobNorm e G := hnormF
    _ ≤ 2 * sqrt C' * (C₃ * sobNorm e G₀) := by gcongr
    _ ≤ 2 * sqrt C' * (C₃ * (C₂ * normSobV ev V e g)) := by gcongr
    _ = 2 * sqrt C' * C₃ * C₂ * normSobV ev V e g := by ring

end Spectral

end BilevelNTK
