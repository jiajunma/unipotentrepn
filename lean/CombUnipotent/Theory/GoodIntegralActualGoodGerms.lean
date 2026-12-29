import CombUnipotent.Theory.GoodIntegralActualGood
import CombUnipotent.Theory.GoodIntegralActualGerms

/-! # From the ordinary character expansions to the good parameter -/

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

abbrev Tests := TestsAt (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h)

variable (c : Cycles b hAtlas k w t h) (v : Tests b hAtlas k w t h)

def hcInputs := hcList (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h) c v

theorem hc_domains :
    (hcInputs b hAtlas k w t h c v).topFamilies = ∅ ∧
    (hcInputs b hAtlas k w t h c v).siegel = ∅ ∧
    (hcInputs b hAtlas k w t h c v).parabolics = ∅ ∧
    (∀ S, (hcInputs b hAtlas k w t h c v).inductionFrames S = ∅) ∧
    (hcInputs b hAtlas k w t h c v).packets = (wallList b hAtlas k w).packets ∧
    (hcInputs b hAtlas k w t h c v).restrictions = (wallList b hAtlas k w).restrictions :=
  ⟨rfl,rfl,rfl,fun _ ↦ rfl,rfl,rfl⟩

theorem recover (z : LocalAssumptions (hcInputs b hAtlas k w t h c v)) :
    LocalAssumptions (inputs b hAtlas k w t h c) :=
  hc_recover (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h) c v z

theorem theorem_2_1_good_HC [z : LocalAssumptions (hcInputs b hAtlas k w t h c v)] :
    ConclusionAt (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h) c k
      (z := recover b hAtlas k w t h c v z) :=
  theorem_2_1_good b hAtlas k w t h c (z := recover b hAtlas k w t h c v z)

theorem theorem_2_1_good_HC_transitions
    [z : LocalAssumptions (omitLengths (hcInputs b hAtlas k w t h c v))]
    (d : Edges (inputs b hAtlas k w t h c)) :
    ConclusionAt (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h) c k
      (z := recover b hAtlas k w t h c v (from_edges z d)) :=
  theorem_2_1_good_HC b hAtlas k w t h c v (z := from_edges z d)

end BMSZ.Theory.GoodIntegral.Actual.GoodRows
