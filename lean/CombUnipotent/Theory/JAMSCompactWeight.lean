import CombUnipotent.Theory.JAMSCompactAction
import CombUnipotent.Theory.JAMSWeakFlow
import CombUnipotent.Theory.JAMSWeightCoefficients
import CombUnipotent.Theory.JAMSWeightCoefficientsProofs
import CombUnipotent.Theory.JAMSWeightCoefficientsIdentities

/-! # A compact invariant form supported at a prescribed dual weight -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open MeasureTheory Analysis CompactRow
open scoped ComplexConjugate InnerProductSpace

variable {G K : Type} [Group G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] (X : Action G) (i : K →* G)

/-- Invariance under a compact subgroup does not require simplicity.
The null space may include all other weights. -/
theorem compact_weight_form
    (hj : Continuous (fun p : X.V × K ↦ X.act (i p.2) p.1))
    (D : Module.End ℂ X.V) (hD : ∀ k x, X.act (i k) (D x) = D (X.act (i k) x))
    (r : ℂ) (L : X.V →L[ℂ] ℂ) (hL : ∃ v, L v ≠ 0) (hr : ∀ y, L (D y) = r * L y) :
    ∃ B : Positive.Form X.V, Continuous (fun p : X.V × X.V ↦ B p.1 p.2) ∧
      (∀ x, Positive.Nonnegative (B x x)) ∧ (∃ x, 0 < (B x x).re) ∧
      (∀ k x y, B (X.act (i k) x) (X.act (i k) y) = B x y) ∧
      ∀ x y, B x (D y) = r * B x y := by
  obtain ⟨v, hv⟩ := hL
  obtain ⟨T, ht⟩ := coefficient_map_exists X i L (inverse_coefficient_continuous X i L hj)
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let μ := Measure.haar (G := K)
  let U := (ContinuousMap.toLp 2 μ ℂ).comp T
  obtain ⟨B, hb⟩ := inner_pullback U
  refine ⟨B, ?_, ?_, ⟨v, ?_⟩, ?_, ?_⟩
  · simp_rw [hb]
    exact (U.continuous.comp continuous_fst).inner (U.continuous.comp continuous_snd)
  · intro x
    rw [hb]
    exact inner_diagonal_sign _
  · rw [hb]
    exact inner_diagonal_pos (compact_l2_detect μ (T v) 1
      ((coefficient_at_one X i L T ht v).symm ▸ hv))
  · intro a x y
    rw [hb, hb]
    change ⟪ContinuousMap.toLp 2 μ ℂ (T (X.act (i a) x)),
      ContinuousMap.toLp 2 μ ℂ (T (X.act (i a) y))⟫_ℂ =
      ⟪ContinuousMap.toLp 2 μ ℂ (T x), ContinuousMap.toLp 2 μ ℂ (T y)⟫_ℂ
    rw [compact_l2_pair, compact_l2_pair]
    exact compact_translate_pair μ a (T x) (T y) _ _
      (fun k ↦ coefficient_translate X i L T ht a k x)
      (fun k ↦ coefficient_translate X i L T ht a k y)
  · intro x y
    rw [hb, hb]
    apply inner_pullback_eigen U D r
    intro z
    have he : T (D z) = r • T z := by
      apply ContinuousMap.ext
      intro k
      change T (D z) k = r * T z k
      rw [ht, hD, hr, ht]
    exact (congrArg (ContinuousMap.toLp 2 μ ℂ) he).trans (map_smul _ _ _)

/-- Move the compact flow to the first argument before differentiating.
No strong derivative of an orbit or of the form is needed. -/
theorem compact_weak_skew {B : Positive.Form X.V}
    (hc : Continuous (fun p : X.V × X.V ↦ B p.1 p.2))
    (hp : ∀ x, Positive.Nonnegative (B x x))
    (hi : ∀ k x y, B (X.act (i k) x) (X.act (i k) y) = B x y)
    {U : ℝ → X.V →L[ℂ] X.V} {A : Module.End ℂ X.V}
    (hu : RankTwo.WeakFlow U A) (hk : ∀ t, ∃ k, ∀ x, U t x = X.act (i k) x)
    (x y : X.V) : B (A x) y + B x (A y) = 0 := by
  have hinv (t : ℝ) (v w : X.V) : B (U t v) (U t w) = B v w := by
    obtain ⟨k, he⟩ := hk t
    rw [he, he, hi]
  obtain ⟨l, hl⟩ := continuous_slice B hc x
  obtain ⟨m, hm⟩ := continuous_slice B hc y
  have h₁ := hu.2.2 y l
  have h₂ := reverse_conjugate_deriv _ _ (hu.2.2 x m)
  have he : (fun t ↦ l (U t y)) = (fun t ↦ conj (m (U (-t) x))) := by
    funext t
    rw [hl, hm, Positive.hermitian hp]
    exact weak_pair_inverse U (fun v w ↦ B v w) hu.1 hu.2.1 hinv t x y
  rw [he] at h₁
  have h := h₁.unique h₂
  rw [hl, hm, Positive.hermitian hp] at h
  rw [h, add_neg_cancel]

end BMSZ.Theory.Paper.JAMS
