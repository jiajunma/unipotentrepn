import CombUnipotent.Theory.GoodIntegralActualGoodAt

/-! # The integral proof from the good parameter and its evaluation -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual.GoodRows
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate
attribute [local instance] SiegelRegistered.assumptions

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

variable (k : Parameter) (w : WallAt b hAtlas k)
    (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
    (c : Cycles b hAtlas k w t h)

/-- Given an evaluation and, when necessary, an index two restriction,
the packet theorem applies directly to the input parameter. -/
theorem theorem_2_1_good [z : LocalAssumptions (inputs b hAtlas k w t h c)] :
    ConclusionAt (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h) c k (z := z) := by
  apply conclusion_at (z := z)
  let _ := combined_core (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h) c z
  exact at_wall b hAtlas k w

theorem theorem_2_1_good_transitions
    [z : LocalAssumptions (omitLengths (inputs b hAtlas k w t h c))]
    (d : Edges (inputs b hAtlas k w t h c)) :
    let _ := from_edges z d
    ConclusionAt (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h) c k (z := from_edges z d) := by
  let _ := from_edges z d
  exact theorem_2_1_good b hAtlas k w t h c

end BMSZ.Theory.GoodIntegral.Actual.GoodRows
