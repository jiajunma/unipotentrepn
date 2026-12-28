import CombUnipotent.Theory.MixedIntegralConclusion
import CombUnipotent.Theory.GoodIntegralActualTraces

/-! # Measured mixed induction without a normalized character formula hypothesis -/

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

variable {D : LocalData} {M : Models} (b : Catalog D M)

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
    (c : CycleDataAt b t h) (w : TestsAt b t h)

theorem theorem_2_1_mixed_smooth [z : LocalAssumptions (smoothList b t h c w)] :
    Conclusion b t h c (z := hc_recover b t h c w (recoverHC b t h c w z)) :=
  theorem_2_1_mixed b t h c
    (z := hc_recover b t h c w (recoverHC b t h c w z))

theorem theorem_2_1_mixed_smooth_transitions
    [z : LocalAssumptions (omitLengths (smoothList b t h c w))]
    (d : Edges (combinedList b t h c)) :
    Conclusion b t h c
      (z := hc_recover b t h c w (recoverHC b t h c w (from_edges z d))) :=
  theorem_2_1_mixed_smooth b t h c w (z := from_edges z d)

end BMSZ.Theory.GoodIntegral.Actual.MixedRows
