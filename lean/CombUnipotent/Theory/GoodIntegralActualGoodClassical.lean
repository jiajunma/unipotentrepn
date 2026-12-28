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

variable {D : LocalData} {M : Models} (b : Catalog D M)

variable (k : Parameter) (w : WallAt b k)
    (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))

variable (c : Cycles b k w t h) (v : ClassicalAt (onWall b k w) (differential b k w t) (weak b k w h))

def classicalInputs :=
  ordinaryList (onWall b k w) (differential b k w t) (weak b k w h) c v

/-- All character comparisons here are on the residual flags. -/
def emptyOuter : CharacterSpace.Parabolic.Realizations (classicalInputs b k w t h c v) :=
  fun _ e ↦ False.elim e

theorem empty_extra :
    (CharacterSpace.Parabolic.onGroups (classicalInputs b k w t h c v)
      (emptyOuter b k w t h c v)).regularModels =
    (classicalInputs b k w t h c v).regularModels :=
  CharacterSpace.Parabolic.unchanged _ _ (fun _ _ _ _ ↦ rfl)

theorem theorem_2_1_good_classical [z : LocalAssumptions (classicalInputs b k w t h c v)] :
    ConclusionAt (onWall b k w) (differential b k w t) (weak b k w h) c k
      (z := recoverRegular b k w t h c (ordinaryTests (onWall b k w) (differential b k w t) (weak b k w h) v) z) :=
  theorem_2_1_good_regular b k w t h c (ordinaryTests (onWall b k w) (differential b k w t) (weak b k w h) v) (z := z)

end BMSZ.Theory.GoodIntegral.Actual.GoodRows
