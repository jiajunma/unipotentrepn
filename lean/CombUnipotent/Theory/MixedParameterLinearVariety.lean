import CombUnipotent.Theory.MixedParameterLinearOrbit

/-! # The type A orbit bound on the complexified defining representation -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Segment
open TypeAPacket
variable {L : A.Linear} {F : Linear.Family L}

open Module

abbrev Space (L : A.Linear) := GoodUnitary.Slots L.rows → ℂ

theorem dimension (L : A.Linear) : finrank ℂ (Space L) = L.rows.sum :=
  (finrank_pi ℂ).trans (GoodUnitary.rank L.rows)

def support (L : A.Linear) (Y : Set (Module.End ℂ (Space L))) : Prop :=
  ∀ T ∈ Y, ∀ i, powerRank T i ≤ (L.rows.drop i).sum

theorem support_iff (Y : Set (Module.End ℂ (Space L))) : support L Y ↔
    ∀ T ∈ Y, ∃ ys, HasColumns T ys ∧ Dominates L.rows ys := by
  constructor
  · intro h T hT
    have ht := h T hT L.rows.length
    rw [powerRank,List.drop_length,List.sum_nil] at ht
    have hn := nilpotent_columns (LinearMap.range_eq_bot.mp
      (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero ht)))
    refine ⟨_,hn,(dominates_iff_ranks ((dimension L).symm.trans hn.size.symm)).mpr ?_⟩
    exact fun i ↦ (hn i).symm.le.trans (h T hT i)
  · intro h T hT i
    obtain ⟨ys,hc,hd⟩ := h T hT
    rw [hc]
    exact (dominates_iff_ranks ((dimension L).symm.trans hc.size.symm)).mp hd i

/-- Interpret the orbit filtration on irreducibles at the given
infinitesimal character using the associated variety in matrix coordinates. -/
structure Variety (F : Linear.Family L) where
  points : Action (Linear.Group L) → Set (Module.End ℂ (Space L))
  reads : ∀ X ∈ F.frame.cw, X.Simple → ∀ d : F.frame.Regular X, d.Central L.rows →
    (F.bound X ↔ support L (points X))

theorem from_flags (p : Linear.Paint L) (Y : Set (Module.End ℂ (Space L)))
    (h : ∀ T ∈ Y, Nonempty (Lowered T
      ((sizes L.quaternionic L.rows).map (degree L.quaternionic)))) :
    support L Y := by
  rw [complex_sizes _ p] at h
  exact fun T hT ↦ (h T hT).some.rank

end Segment

end BMSZ.Theory.MixedParameter
