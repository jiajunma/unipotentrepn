import CombUnipotent.Theory.JAMSMinimalCover

/-! # The minimal dual partition for both unitary rows -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ.Theory.Paper.JAMS.RankTwo BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ.Theory.Paper.JAMS.PolarPath
open scoped Real ComplexConjugate
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Opposition
open scoped Matrix.Norms.Operator
open BMSZ.Theory.Paper.JAMS.Family
open MeasureTheory Filter Topology
open BMSZ.Theory.UnitaryLift
open scoped Matrix
open BMSZ.Theory.Paper.JAMS.Highest

theorem remaining_unitary_iff_nonminimal :
    RemainingUnitaryStatement ↔ NonminimalUnitaryStatement := by
  exact minimal_remove_genuine (fun z _ _ hn _ X h ↦ minimal_genuine_unitary hn h)

theorem unitary_iff_without_minimal :
    UnitaryStatement ↔ NonminimalUnitaryStatement := by
  exact unitary_iff_remaining.trans (minimal_remove_genuine (fun z _ _ hn _ X h ↦ minimal_genuine_unitary hn h))

theorem unitary_minimal {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} (hn : 2 ≤ z.1+z.2) (h :
    SpecialUnitary cv z [z.1+z.2-1,1] X) :
    UnitaryLift.Unitarizable X := by
  rcases eq_or_lt_of_le hn with he | he
  · exact unitary_total_at_most_two (by omega) h
  · exact minimal_of_even_indefinite (fun z _ _ hn _ X h ↦ minimal_genuine_unitary hn h) h

theorem unitary_minimal_of_packet {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} (h :
    SpecialUnitary cv z [z.1+z.2-1,1] X) :
    UnitaryLift.Unitarizable X := by
  exact minimal_of_even_indefinite (fun z _ _ hn _ X h ↦ minimal_genuine_unitary hn h) h

theorem theorem21_without_minimal :
    BMSZ.Theory.Paper.Theorem21 ↔ RemainingLinearStatement ∧ NonminimalUnitaryStatement ∧
      PositiveRankClassicalStatement := by
  rw [reduced_one_one, minimal_remove_genuine (fun z _ _ hn _ X h ↦ minimal_genuine_unitary hn h)]

end BMSZ.Theory.Paper.JAMS
