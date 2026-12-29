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

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

variable (k : Parameter) (w : WallAt b hAtlas k)
    (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))


variable (c : Cycles b hAtlas k w t h) (v : Tests b hAtlas k w t h)

def smoothInputs := smoothList (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h) c v

theorem smooth_domains :
    (∀ L G : Type, ∀ [_root_.Group L] [_root_.Group G],
      (smoothInputs b hAtlas k w t h c v).traceModels L G = ∅) ∧
    (smoothInputs b hAtlas k w t h c v).topFamilies = ∅ ∧
    (smoothInputs b hAtlas k w t h c v).siegel = ∅ ∧
    (smoothInputs b hAtlas k w t h c v).parabolics = ∅ ∧
    (∀ S, (smoothInputs b hAtlas k w t h c v).inductionFrames S = ∅) ∧
    (smoothInputs b hAtlas k w t h c v).packets = (wallList b hAtlas k w).packets ∧
    (smoothInputs b hAtlas k w t h c v).restrictions = (wallList b hAtlas k w).restrictions :=
  ⟨fun _ _ _ _ ↦ rfl,rfl,rfl,rfl,fun _ ↦ rfl,rfl,rfl⟩

theorem recoverSmooth (z : LocalAssumptions (smoothInputs b hAtlas k w t h c v)) :
    LocalAssumptions (inputs b hAtlas k w t h c) :=
  recover b hAtlas k w t h c v (recoverHC (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h) c v z)

theorem theorem_2_1_good_smooth [z : LocalAssumptions (smoothInputs b hAtlas k w t h c v)] :
    ConclusionAt (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h) c k
      (z := recoverSmooth b hAtlas k w t h c v z) :=
  theorem_2_1_good b hAtlas k w t h c (z := recoverSmooth b hAtlas k w t h c v z)

theorem theorem_2_1_good_smooth_transitions
    [z : LocalAssumptions (omitLengths (smoothInputs b hAtlas k w t h c v))]
    (d : Edges (inputs b hAtlas k w t h c)) :
    ConclusionAt (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h) c k
      (z := recoverSmooth b hAtlas k w t h c v (from_edges z d)) :=
  theorem_2_1_good_smooth b hAtlas k w t h c v (z := from_edges z d)

end BMSZ.Theory.GoodIntegral.Actual.GoodRows
