import CombUnipotent.Theory.MixedIntegralConclusion
import CombUnipotent.Theory.GoodIntegralActualRegular

/-! # Application to mixed parameters via local integrability and finite rank trace -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual.MixedRows
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate
attribute [local instance] SiegelRegistered.assumptions

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
    (c : CycleDataAt b hAtlas t h) (w : CharacterTests b hAtlas t h)

theorem theorem_2_1_mixed_regular [z : LocalAssumptions (regularList b hAtlas t h c w)] :
    Conclusion b hAtlas t h c (z := regular_recover b hAtlas t h c w z) :=
  theorem_2_1_mixed b hAtlas t h c
    (z := regular_recover b hAtlas t h c w z)

theorem theorem_2_1_mixed_regular_transitions
    [z : LocalAssumptions (omitLengths (regularList b hAtlas t h c w))]
    (d : Edges (combinedList b hAtlas t h c)) :
    Conclusion b hAtlas t h c
      (z := regular_recover b hAtlas t h c w (from_edges z d)) :=
  theorem_2_1_mixed_regular b hAtlas t h c w (z := from_edges z d)

end BMSZ.Theory.GoodIntegral.Actual.MixedRows
