import CombUnipotent.Theory.GoodIntegralActualGoodGerms
import CombUnipotent.Theory.GoodIntegralActualTraces

/-! # The good parameter from local characters and smooth trace data -/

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


variable (c : Cycles b k w t h) (v : Tests b k w t h)

def smoothInputs := smoothList (onWall b k w) (differential b k w t) (weak b k w h) c v

theorem smooth_domains :
    (∀ L G : Type, ∀ [_root_.Group L] [_root_.Group G],
      (smoothInputs b k w t h c v).traceModels L G = ∅) ∧
    (smoothInputs b k w t h c v).topFamilies = ∅ ∧
    (smoothInputs b k w t h c v).siegel = ∅ ∧
    (smoothInputs b k w t h c v).parabolics = ∅ ∧
    (∀ S, (smoothInputs b k w t h c v).inductionFrames S = ∅) ∧
    (smoothInputs b k w t h c v).packets = (wallList b k w).packets ∧
    (smoothInputs b k w t h c v).restrictions = (wallList b k w).restrictions :=
  ⟨fun _ _ _ _ ↦ rfl,rfl,rfl,rfl,fun _ ↦ rfl,rfl,rfl⟩

theorem recoverSmooth (z : LocalAssumptions (smoothInputs b k w t h c v)) :
    LocalAssumptions (inputs b k w t h c) :=
  recover b k w t h c v (recoverHC (onWall b k w) (differential b k w t) (weak b k w h) c v z)

theorem theorem_2_1_good_smooth [z : LocalAssumptions (smoothInputs b k w t h c v)] :
    ConclusionAt (onWall b k w) (differential b k w t) (weak b k w h) c k
      (z := recoverSmooth b k w t h c v z) :=
  theorem_2_1_good b k w t h c (z := recoverSmooth b k w t h c v z)

theorem theorem_2_1_good_smooth_transitions
    [z : LocalAssumptions (omitLengths (smoothInputs b k w t h c v))]
    (d : Edges (inputs b k w t h c)) :
    ConclusionAt (onWall b k w) (differential b k w t) (weak b k w h) c k
      (z := recoverSmooth b k w t h c v (from_edges z d)) :=
  theorem_2_1_good_smooth b k w t h c v (z := from_edges z d)

end BMSZ.Theory.GoodIntegral.Actual.GoodRows
