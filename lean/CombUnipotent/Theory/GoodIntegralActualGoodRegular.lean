import CombUnipotent.Theory.GoodIntegralActualGoodGerms
import CombUnipotent.Theory.GoodIntegralActualRegular

/-! # Application to good parameters using only single-group HC traces -/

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

variable (c : Cycles b k w t h) (v : CharacterTests (onWall b k w) (differential b k w t) (weak b k w h))

def regularInputs := regularList (onWall b k w) (differential b k w t) (weak b k w h) c v

theorem regular_domains :
    (∀ L G : Type, ∀ [_root_.Group L] [_root_.Group G],
      (regularInputs b k w t h c v).traceModels L G = ∅) ∧
    (regularInputs b k w t h c v).nuclearModels = ∅ ∧
    (regularInputs b k w t h c v).kernelProblems = ∅ ∧
    (regularInputs b k w t h c v).topFamilies = ∅ ∧
    (regularInputs b k w t h c v).siegel = ∅ ∧
    (regularInputs b k w t h c v).parabolics = ∅ ∧
    (∀ S, (regularInputs b k w t h c v).inductionFrames S = ∅) ∧
    (regularInputs b k w t h c v).packets = (wallList b k w).packets ∧
    (regularInputs b k w t h c v).restrictions = (wallList b k w).restrictions :=
  ⟨fun _ _ _ _ ↦ rfl,rfl,rfl,rfl,rfl,rfl,fun _ ↦ rfl,rfl,rfl⟩

theorem recoverRegular (z : LocalAssumptions (regularInputs b k w t h c v)) :
    LocalAssumptions (inputs b k w t h c) :=
  regular_recover (onWall b k w) (differential b k w t) (weak b k w h) c v z

theorem theorem_2_1_good_regular [z : LocalAssumptions (regularInputs b k w t h c v)] :
    ConclusionAt (onWall b k w) (differential b k w t) (weak b k w h) c k
      (z := recoverRegular b k w t h c v z) :=
  theorem_2_1_good b k w t h c (z := recoverRegular b k w t h c v z)

theorem theorem_2_1_good_regular_transitions
    [z : LocalAssumptions (omitLengths (regularInputs b k w t h c v))]
    (d : Edges (inputs b k w t h c)) :
    ConclusionAt (onWall b k w) (differential b k w t) (weak b k w h) c k
      (z := recoverRegular b k w t h c v (from_edges z d)) :=
  theorem_2_1_good_regular b k w t h c v (z := from_edges z d)

end BMSZ.Theory.GoodIntegral.Actual.GoodRows
