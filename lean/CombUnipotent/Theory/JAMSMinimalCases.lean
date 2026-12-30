import CombUnipotent.Theory.JAMSNonminimalUnitary
import CombUnipotent.Theory.JAMSCompact
import CombUnipotent.Theory.JAMSFiniteTypeACompact
import CombUnipotent.Theory.JAMSMinimalDirections

/-! # The small signatures and the remaining unitary assertion -/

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

theorem minimal_large_cover {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} (hn : 3 ≤ z.1+z.2)
    (h : SpecialUnitary cv z [z.1+z.2-1,1] X) :
    cv = true ∧ (z.1+z.2)%2 = 0 := by
  cases cv with
  | false => exact (no_ordinary_minimal hn h).elim
  | true => exact ⟨rfl, cover_even_or_odd _ (no_odd_genuine h)⟩

theorem remaining_unitary_split_minimal :
    RemainingUnitaryStatement ↔ (∀ (z : Signs), 0 < z.1 → 0 < z.2 → 3 ≤ z.1+z.2 → (z.1+z.2)%2 =
      0 → ∀ X : Action (Unitary true z), SpecialUnitary true z [z.1+z.2-1,1] X →
      UnitaryLift.Unitarizable X) ∧ NonminimalUnitaryStatement := by
  constructor
  · intro h
    refine ⟨?_, fun cv z hp hq hn hev xs hl _ ↦ h cv z hp hq hn hev xs hl⟩
    intro z hp hq hn hev
    exact h true z hp hq hn (fun _ ↦ hev) [z.1 + z.2 - 1, 1] (by simp)
  · rintro ⟨h, hother⟩ cv z hp hq hn hev xs hl X hx
    by_cases he : xs = [z.1 + z.2 - 1, 1]
    · subst xs
      cases cv with
      | false => exact (no_ordinary_minimal hn hx).elim
      | true => exact h z hp hq hn (hev rfl) X hx
    · exact hother cv z hp hq hn hev xs hl he X hx

theorem unitary_iff_remaining :
    UnitaryStatement ↔ RemainingUnitaryStatement := by
  exact unitary_iff_indefinite.trans (indefinite_iff_multirow.trans multirow_unitary_iff_remaining)

theorem unitary_infinite_signature {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {xs :
    DualPart} (h : SpecialUnitary cv z xs X) (hi : ¬ FiniteDimensional ℂ X.V) :
    0 < z.1 ∧ 0 < z.2 := by
  have hne : ¬ (z.1 = 0 ∨ z.2 = 0) := fun hz ↦ hi (Family.definite_finite h hz)
  omega

theorem unitary_multirow_infinite {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {xs :
    DualPart} (h : SpecialUnitary cv z xs X) (hl : 2 ≤ xs.length) :
    ¬ FiniteDimensional ℂ X.V := by
  intro hfd
  have hle := (Family.unitary_finite_iff h).mp hfd
  omega

theorem unitary_total_at_most_two {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} (hn : ¬ 3 ≤
    z.1+z.2) {xs : DualPart} (h : SpecialUnitary cv z xs X) :
    UnitaryLift.Unitarizable X := by
  by_cases hz : z.1 = 0 ∨ z.2 = 0
  · exact compact_unitary cv z hz xs X h
  · obtain rfl := small_indefinite_signature z (by omega) (by omega) hn
    exact unitary_one_one h

end BMSZ.Theory.Paper.JAMS
