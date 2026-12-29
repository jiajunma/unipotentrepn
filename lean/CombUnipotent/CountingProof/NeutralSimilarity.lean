import CombUnipotent.CountingProof.NeutralCorrection

/-! # Similarity of the neutral operators over the raising operator

An equivalence for the two raising operators can be changed into a
simultaneous equivalence for the raising and neutral operators. The
argument works in all finite dimensions, including the zero space.
Only linear similarity is asserted.
-/

noncomputable section

namespace BMSZ.Counting.Neutral
open LinearMap Module
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem descend (A : Triple V) (B : Triple W) (r : ℕ) (T : V →ₗ[ℂ] W)
    (ht : Function.Bijective T) (he : (onMaps A B).E T = 0)
    (hf : ((onMaps A B).F^(r+1)) T = 0) :
    ∃ U : V →ₗ[ℂ] W, Function.Bijective U ∧ (onMaps A B).E U = 0 ∧ (onMaps A B).H U = 0 := by
  induction r generalizing T with
  | zero =>
    rw [pow_one] at hf
    exact ⟨T, ht, he, highest_and_lowest _ he hf⟩
  | succ r ih =>
    exact ih _ (adjust_bijective A B ht he (r+1)) (adjust_highest _ he _)
      (adjust_shortens _ he (Nat.succ_ne_zero _) hf)

theorem intertwine_neutral (A : Triple V) (B : Triple W) (T : V ≃ₗ[ℂ] W)
    (ht : ∀ x, B.E (T x) = T (A.E x)) :
    ∃ U : V ≃ₗ[ℂ] W, (∀ x, B.E (U x) = U (A.E x)) ∧ ∀ x, B.H (U x) = U (A.H x) := by
  obtain ⟨r, hr⟩ := lowering_nilpotent (onMaps A B)
  obtain ⟨U, hu, he, hh⟩ := descend A B r T.toLinearMap T.bijective
    ((difference_zero A.E B.E T.toLinearMap).mpr ht) (by rw [pow_succ, hr, zero_mul]; rfl)
  exact ⟨LinearEquiv.ofBijective U hu, (difference_zero A.E B.E U).mp he,
    (difference_zero A.H B.H U).mp hh⟩

theorem neutral_of_ranks (A : Triple V) (B : Triple W)
    (hr : ∀ i, BMSZ.Orbit.powerRank A.E i = BMSZ.Orbit.powerRank B.E i) :
    ∃ U : V ≃ₗ[ℂ] W, (∀ x, B.E (U x) = U (A.E x)) ∧ ∀ x, B.H (U x) = U (A.H x) := by
  obtain ⟨T, ht⟩ := BMSZ.Orbit.Jordan.similar_of_ranks
    (raising_nilpotent A) (raising_nilpotent B) hr
  exact intertwine_neutral A B T ht
end BMSZ.Counting.Neutral
