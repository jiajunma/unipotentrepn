import CombUnipotent.Theory.JAMSCoverAction

/-! # Both sheets of the cover give exactly the same automorphisms -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem cover_full_surjective (n : ℕ) :
    Function.Surjective ((linearUnit n).comp (detProjection n)) := by
  intro g
  obtain ⟨a, ha⟩ := cover_surjective n g.val
  exact ⟨a, Subtype.ext ha⟩

theorem cover_action_eq {n : ℕ} {a b : detCover n} (h : detProjection n a = detProjection n b) :
    coveredAction n a = coveredAction n b := by
  exact congrArg (fun g ↦ Family.linear.fullAction n (linearUnit n g)) h

theorem cover_sheets {n : ℕ} (a : detCover n) :
    ∃ b : detCover n, b ≠ a ∧ detProjection n b = detProjection n a ∧ ∀ c : detCover n,
      detProjection n c = detProjection n a → c = a ∨ c = b := by
  let b : detCover n :=
    ⟨(a.val.1, -a.val.2), cover_other_sheet a.val.1 a.val.2 a.property⟩
  refine ⟨b, ?_, ?_, ?_⟩
  · intro h
    apply cover_pair_distinct a.val.1 a.val.2
    exact (congrArg Subtype.val h).symm
  · rfl
  · intro c hc
    have hsq : c.val.2 ^ 2 = a.val.2 ^ 2 := by
      calc
        c.val.2 ^ 2 = GeneralLinearGroup.det (detProjection n c) := cover_coordinate c
        _ = GeneralLinearGroup.det (detProjection n a) := by rw [hc]
        _ = a.val.2 ^ 2 := (cover_coordinate a).symm
    rcases cover_fibre_values hsq with h | h
    · left
      exact Subtype.ext (Prod.ext hc h)
    · right
      exact Subtype.ext (Prod.ext hc h)

theorem cover_range (n : ℕ) :
    Set.range (coveredAction n) = Set.range (Family.linear.fullAction n) := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨linearUnit n (detProjection n a), rfl⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨a, ha⟩ := cover_surjective n h.val
    refine ⟨a, ?_⟩
    have h' : linearUnit n (detProjection n a) = h := by
      apply Subtype.ext
      exact ha
    exact congrArg (Family.linear.fullAction n) h'

end BMSZ.Theory.Paper.JAMS.Family
