import CombUnipotent.Theory.GoodIntegralActualGoodRegular
import CombUnipotent.Theory.GoodIntegralActualOrdinary

/-! # The ordinary test spaces at a good parameter -/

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

variable (c : Cycles b hAtlas k w t h) (v : ClassicalAt (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h))

def classicalInputs :=
  ordinaryList (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h) c v

/-- All character comparisons here are on the residual flags. -/
def emptyOuter : CharacterSpace.Parabolic.Realizations (classicalInputs b hAtlas k w t h c v) :=
  fun _ e ↦ False.elim e

theorem empty_extra :
    (CharacterSpace.Parabolic.onGroups (classicalInputs b hAtlas k w t h c v)
      (emptyOuter b hAtlas k w t h c v)).regularModels =
    (classicalInputs b hAtlas k w t h c v).regularModels :=
  CharacterSpace.Parabolic.unchanged _ _ (fun _ _ _ _ ↦ rfl)

theorem theorem_2_1_good_classical [z : LocalAssumptions (classicalInputs b hAtlas k w t h c v)] :
    ConclusionAt (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h) c k
      (z := recoverRegular b hAtlas k w t h c (ordinaryTests (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h) v) z) :=
  theorem_2_1_good_regular b hAtlas k w t h c (ordinaryTests (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h) v) (z := z)

end BMSZ.Theory.GoodIntegral.Actual.GoodRows
