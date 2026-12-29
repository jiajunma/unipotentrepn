import CombUnipotent.Theory.JAMSMatrixFlow
import CombUnipotent.Theory.JAMSCoefficientMaximum
import CombUnipotent.Theory.JAMSCoefficientMaximumIdentities
import CombUnipotent.Theory.JAMSCoefficientMaximumProofs

/-! # A compact maximum principle for a sum of weak squares -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Analysis InducedUnitary RankTwo CompactTest

/-- At a real maximum, a derivative with a derivative at zero cannot
have positive slope there. No continuity of the second derivative is needed. -/
theorem peak_second {f g : ℝ → ℝ} {z : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : HasDerivAt g z 0)
    (hm : ∀ t, f t ≤ f 0) : z ≤ 0 := by
  by_contra! hz
  obtain ⟨t, ht, hp⟩ := positive_derivative_interval hg hz (peak_first_derivative (hf 0) hm)
  exact peak_interval_contradiction hf hm ht hp

theorem weak_square_nonpos {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {A : ℝ → V →L[ℂ] V} {D : Module.End ℂ V} (ha : WeakFlow A D)
    (v : V) (L : V →L[ℂ] ℂ) (hm : ∀ t, (L (A t v)).re ≤ (L v).re) :
    (L (D (D v))).re ≤ 0 := by
  apply peak_second (f := fun t ↦ (L (A t v)).re) (g := fun t ↦ (L (A t (D v))).re)
  · intro t
    exact coefficient_real_derivative (weak_right ha v L t)
  · exact coefficient_real_derivative (ha.2.2 (D v) L)
  · simp only [ha.1]
    exact hm

variable {G : Type} [Group G] [TopologicalSpace G] (X : Action G)
    [Nontrivial X.V] [SeparatingDual ℂ X.V]

theorem peak_coefficient (ho : ∀ v, Continuous fun g ↦ X.act g v) {K : Set G}
    (hk : IsCompact K) (h₁ : 1 ∈ K) :
    ∃ (v : X.V) (L : X.V →L[ℂ] ℂ), L v = 1 ∧
      ∀ g : G, (∀ k ∈ K, k * g ∈ K) → (L (X.act g v)).re ≤ (L v).re := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X.V)
  obtain ⟨l, hl⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hv
  let f : G → ℂ := fun g ↦ l (X.act g v)
  have hf : f 1 ≠ 0 := by
    unfold f
    rw [map_one]
    exact hl
  obtain ⟨k, hK, hn, hb⟩ := compact_peak hk h₁ f (l.continuous.comp (ho v)) hf
  let L := (f k)⁻¹ • l.comp (operators X k)
  have he : L v = 1 := inv_mul_cancel₀ hn
  refine ⟨v, L, he, ?_⟩
  intro g hg
  have hb' := peak_scale hn (hb (k * g) (hg k hK))
  rw [he, Complex.one_re]
  change ((f k)⁻¹ * l ((X.act k * X.act g) v)).re ≤ 1
  rw [← map_mul]
  exact hb'

/-- This applies even if the coefficient space is infinite dimensional
and has no given invariant Hermitian form. -/
theorem compact_squares {ι : Type} [Fintype ι] (ho : ∀ v, Continuous fun g ↦ X.act g v)
    {K : Set G} (hk : IsCompact K) (h₁ : 1 ∈ K)
    (c : ι → ℝ → G) (D : ι → Module.End ℂ X.V)
    (hc : ∀ i t, ∀ k ∈ K, k * c i t ∈ K)
    (hd : ∀ i, WeakFlow (fun t ↦ operators X (c i t)) (D i))
    {z : ℂ} (hz : ∀ v, (∑ i, D i (D i v)) = z • v) :
    z.re ≤ 0 := by
  obtain ⟨v, L, he, hL⟩ := peak_coefficient X ho hk h₁
  refine square_scalar_sign (fun i ↦ L (D i (D i v))) ?_ ?_
  · rw [← map_sum, hz, map_smul, he, smul_eq_mul, mul_one]
  · intro i
    exact weak_square_nonpos (hd i) v L (fun t ↦ hL (c i t) (hc i t))

end BMSZ.Theory.Paper.JAMS
