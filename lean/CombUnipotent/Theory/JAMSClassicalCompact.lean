import CombUnipotent.Theory.JAMSClassicalRank

/-! # The classical part of Theorem 2.1 at real rank zero -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Analysis.RootDensity Analysis.SectionTen.InductionStep.ClassicalGroup
open Orbit UnitaryLift

/-- The compact subgroup is the full inverse image of the zero Cartan fibre.
This includes every element of the covering kernel. -/
theorem rank_zero_compact (s : Signature) (h : s.rank = 0) :
    CompactSpace (standardGroup s).G := by
  have hr : (standardGroup s).sig.rank = 0 := by rw [standardGroup_sig, h]
  have := (standardGroup s).native.compact
  apply CompactRow.compact_of_full_subgroup (standardGroup s).native.K
  intro g
  exact (CompactRow.compact_preimage_iff _ g).mp (CompactRow.coord_vanishes _ hr g)

theorem compact_classical (s : Signature) (hr : s.rank = 0)
    (xs : DualPart) (X : Action (standardGroup s).G) (h : SpecialClassical s xs X) :
    Unitarizable X := by
  have := rank_zero_compact s hr
  exact CompactRow.unitary_on_compact_classical s xs X h

/-- No parity or connectedness restriction is added to the remaining six rows. -/
def PositiveRankClassicalStatement : Prop :=
  ∀ (s : Signature), 0 < s.rank →
    ∀ (xs : DualPart) (X : Action (standardGroup s).G),
      SpecialClassical s xs X → Unitarizable X

theorem classical_iff_positive_rank : ClassicalStatement ↔ PositiveRankClassicalStatement := by
  refine ⟨fun h s _ ↦ h s, ?_⟩
  intro h s xs X hx
  rcases Nat.eq_zero_or_pos s.rank with hr | hr
  · exact compact_classical s hr xs X hx
  · exact h s hr xs X hx

theorem compact_reduction : Theorem21 ↔
    LinearStatement ∧ IndefiniteUnitaryStatement ∧ PositiveRankClassicalStatement := by
  rw [by_family, unitary_iff_indefinite, classical_iff_positive_rank]

end BMSZ.Theory.Paper.JAMS
