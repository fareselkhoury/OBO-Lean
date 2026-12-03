/-
# Lemma D.3: Lipschitz continuity of the NTK error in the outer variable

`lemma_D3`: the map `ω ↦ h^NTK_{t,ω} - h⋆_ω` is `G(1 + κ n/λ₀)`-Lipschitz into `L²(𝒳)`.
-/
import BilevelNTK.NTK
import BilevelNTK.Hypergradient

open scoped Matrix RealInnerProductSpace
open Matrix Set Filter MeasureTheory

noncomputable section

namespace BilevelNTK

variable {n : ℕ}

/-! ### Lemma D.3 — Lipschitz continuity of the inner NTK error in `ω` -/

section D3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {T 𝒳 𝒵 : Type*} [MeasurableSpace T] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

omit [CompleteSpace E] in
/-- **Lemma D.3**. Let `t_1, …, t_n` be the inner training samples, `Y_ω = (g_ω(z_i))_i` the
inner targets and, for each `ω`, `h^NTK_{·,ω}` the NTK gradient flow (24) with targets `Y_ω`.
On the event `E_{λ₀}` (`K/n` is `λ₀/n`-coercive), for every `t ≥ 0` and `ω, ω' ∈ U`,
`Ψ(ω) = h^NTK_{t,ω} - h⋆_ω` satisfies, for `P`-a.e. sample,
`|Ψ(ω) - Ψ(ω')| ≤ L_Ψ ‖ω - ω'‖`,  `L_Ψ = G(1 + κ n/λ₀)`,
hence `‖Ψ(ω) - Ψ(ω')‖_{L²(𝒳)} ≤ L_Ψ ‖ω - ω'‖`. -/
theorem lemma_D3 (pb : BilevelLS E T 𝒳 𝒵) (hn : 0 < n) (ts : Fin n → T)
    {Kf : 𝒳 → 𝒳 → ℝ} (hsym : ∀ x y, Kf x y = Kf y x) {κ : ℝ} (hκ : ∀ x y, |Kf x y| ≤ κ)
    {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hA : Coercive ((1 / (n : ℝ)) • gram Kf (fun i => pb.X (ts i))) (lam0 / n))
    (hNTK : E → ℝ → 𝒳 → ℝ)
    (hflow : ∀ ω, IsNTKFlow Kf (fun i => pb.X (ts i)) (fun i => pb.g ω (pb.Z (ts i))) (hNTK ω))
    {t : ℝ} (ht : 0 ≤ t) {ω ω' : E} (hω : ω ∈ pb.U) (hω' : ω' ∈ pb.U) :
    (∀ᵐ s ∂pb.P, |(hNTK ω t (pb.X s) - pb.hstar ω s) - (hNTK ω' t (pb.X s) - pb.hstar ω' s)|
        ≤ pb.G * (1 + κ * n / lam0) * ‖ω - ω'‖) ∧
    ∫ s, ((hNTK ω t (pb.X s) - pb.hstar ω s) - (hNTK ω' t (pb.X s) - pb.hstar ω' s)) ^ 2 ∂pb.P
        ≤ (pb.G * (1 + κ * n / lam0) * ‖ω - ω'‖) ^ 2 := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set xs : Fin n → 𝒳 := fun i => pb.X (ts i)
  have hG : (gram Kf xs).IsHermitian := gram_isHermitian hsym
  have hμ : 0 < lam0 / n := by positivity
  -- estimator term (Lemmas D.1, D.2)
  have hest : ∀ x, |hNTK ω t x - hNTK ω' t x| ≤ κ * n / lam0 * pb.G * ‖ω - ω'‖ := by
    intro x
    rw [lemma_D1 hG (hflow ω) hμ hA ht, lemma_D1 hG (hflow ω') hμ hA ht, PhiOp_sub]
    have hD2 := lemma_D2 hG hn hκ hlam0 hA ((fun i => pb.g ω (pb.Z (ts i))) -
      fun i => pb.g ω' (pb.Z (ts i))) ht x
    have hY : nsq ((fun i => pb.g ω (pb.Z (ts i))) - fun i => pb.g ω' (pb.Z (ts i)))
        ≤ n * (pb.G * ‖ω - ω'‖) ^ 2 := by
      rw [nsq_eq_sum]
      calc ∑ i, (((fun i => pb.g ω (pb.Z (ts i))) - fun i => pb.g ω' (pb.Z (ts i))) i) ^ 2
          ≤ ∑ _i : Fin n, (pb.G * ‖ω - ω'‖) ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (pb.g_lipschitz _ hω hω') 2
        _ = n * (pb.G * ‖ω - ω'‖) ^ 2 := by simp
    have hsY : Real.sqrt (nsq ((fun i => pb.g ω (pb.Z (ts i))) - fun i => pb.g ω' (pb.Z (ts i))))
        ≤ Real.sqrt n * (pb.G * ‖ω - ω'‖) := by
      rw [← Real.sqrt_sq (by have := pb.G_nonneg; positivity : 0 ≤ pb.G * ‖ω - ω'‖),
        ← Real.sqrt_mul hnr.le]
      exact Real.sqrt_le_sqrt hY
    have hκ0 : 0 ≤ κ := le_trans (abs_nonneg _) (hκ x x)
    calc _ ≤ κ * Real.sqrt n / lam0 * Real.sqrt (nsq ((fun i => pb.g ω (pb.Z (ts i))) -
          fun i => pb.g ω' (pb.Z (ts i)))) := hD2
      _ ≤ κ * Real.sqrt n / lam0 * (Real.sqrt n * (pb.G * ‖ω - ω'‖)) := by gcongr
      _ = κ * (Real.sqrt n * Real.sqrt n) / lam0 * pb.G * ‖ω - ω'‖ := by ring
      _ = κ * n / lam0 * pb.G * ‖ω - ω'‖ := by rw [Real.mul_self_sqrt hnr.le]
  have hae : ∀ᵐ s ∂pb.P, |(hNTK ω t (pb.X s) - pb.hstar ω s) - (hNTK ω' t (pb.X s) - pb.hstar ω' s)|
      ≤ pb.G * (1 + κ * n / lam0) * ‖ω - ω'‖ := by
    filter_upwards [pb.prop_F4_ae hω hω'] with s hs
    have e : (hNTK ω t (pb.X s) - pb.hstar ω s) - (hNTK ω' t (pb.X s) - pb.hstar ω' s)
        = (hNTK ω t (pb.X s) - hNTK ω' t (pb.X s)) - (pb.hstar ω s - pb.hstar ω' s) := by ring
    rw [e]
    calc _ ≤ |hNTK ω t (pb.X s) - hNTK ω' t (pb.X s)| + |pb.hstar ω s - pb.hstar ω' s| :=
          abs_sub _ _
      _ ≤ κ * n / lam0 * pb.G * ‖ω - ω'‖ + pb.G * ‖ω - ω'‖ := add_le_add (hest _) hs
      _ = pb.G * (1 + κ * n / lam0) * ‖ω - ω'‖ := by ring
  refine ⟨hae, ?_⟩
  have : ∫ s, ((hNTK ω t (pb.X s) - pb.hstar ω s) - (hNTK ω' t (pb.X s) - pb.hstar ω' s)) ^ 2 ∂pb.P
      ≤ ∫ _s, (pb.G * (1 + κ * n / lam0) * ‖ω - ω'‖) ^ 2 ∂pb.P := by
    apply integral_mono_of_nonneg (Eventually.of_forall fun s => sq_nonneg _) (integrable_const _)
    filter_upwards [hae] with s hs
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  simpa using this

end D3

end BilevelNTK
