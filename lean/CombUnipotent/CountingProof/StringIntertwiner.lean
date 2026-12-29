import CombUnipotent.CountingProof.NeutralBasis

/-! # Transporting all three operators of a string decomposition

On the space of linear maps a highest vector of weight zero is
killed by the lowering operator. This recovers the missing
intertwining equation for any simultaneous map for E and H.
-/

noncomputable section

namespace BMSZ.Counting.Neutral
open Module

open LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem lowering_zero_of_highest_zero (A : Triple V) {x : V}
    (he : A.E x = 0) (hh : A.H x = 0) : A.F x = 0 := by
  have step (r : ℕ) (h : (A.F ^ (r + 1)) x = 0) : A.F x = 0 := by
    induction r with
    | zero => simpa using h
    | succ r ih =>
      apply ih
      simpa only [adjust, hh, smul_zero, sub_zero] using
        adjust_shortens A he (Nat.succ_ne_zero r) h
  obtain ⟨r, hr⟩ := lowering_nilpotent A
  exact step r (by rw [pow_succ, hr, zero_mul]; rfl)

theorem intertwine_lowering (A : Triple V) (B : Triple W) (T : V →ₗ[ℂ] W)
    (he : ∀ x, B.E (T x) = T (A.E x)) (hh : ∀ x, B.H (T x) = T (A.H x)) :
    ∀ x, B.F (T x) = T (A.F x) :=
  (difference_zero A.F B.F T).mp (lowering_zero_of_highest_zero (onMaps A B)
    ((difference_zero A.E B.E T).mpr he) ((difference_zero A.H B.H T).mpr hh))

theorem triple_strings (A : Triple V) {xs : DualPart} (hs : xs.SortedGE)
    (h : HasColumns A.E (diagram xs hs).transpose.colLens) :
    ∃ u : V ≃ₗ[ℂ] Strings xs,
      (∀ x, (strings xs).E (u x) = u (A.E x)) ∧
      (∀ x, (strings xs).H (u x) = u (A.H x)) ∧
      ∀ x, (strings xs).F (u x) = u (A.F x) := by
  obtain ⟨u, he, hh⟩ := compare_strings A hs h
  exact ⟨u, he, hh, intertwine_lowering A (strings xs) u.toLinearMap he hh⟩

end BMSZ.Counting.Neutral
