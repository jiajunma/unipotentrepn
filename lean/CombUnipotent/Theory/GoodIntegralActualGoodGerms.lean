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

variable {D : LocalData} {M : Models} (b : Catalog D M)

variable (k : Parameter) (w : WallAt b k)
    (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))

abbrev Tests := TestsAt (onWall b k w) (differential b k w t) (weak b k w h)

variable (c : Cycles b k w t h) (v : Tests b k w t h)

def hcInputs := hcList (onWall b k w) (differential b k w t) (weak b k w h) c v

theorem hc_domains :
    (hcInputs b k w t h c v).topFamilies = ∅ ∧
    (hcInputs b k w t h c v).siegel = ∅ ∧
    (hcInputs b k w t h c v).parabolics = ∅ ∧
    (∀ S, (hcInputs b k w t h c v).inductionFrames S = ∅) ∧
    (hcInputs b k w t h c v).packets = (wallList b k w).packets ∧
    (hcInputs b k w t h c v).restrictions = (wallList b k w).restrictions :=
  ⟨rfl,rfl,rfl,fun _ ↦ rfl,rfl,rfl⟩

theorem recover (z : LocalAssumptions (hcInputs b k w t h c v)) :
    LocalAssumptions (inputs b k w t h c) :=
  hc_recover (onWall b k w) (differential b k w t) (weak b k w h) c v z

theorem theorem_2_1_good_HC [z : LocalAssumptions (hcInputs b k w t h c v)] :
    ConclusionAt (onWall b k w) (differential b k w t) (weak b k w h) c k
      (z := recover b k w t h c v z) :=
  theorem_2_1_good b k w t h c (z := recover b k w t h c v z)

theorem theorem_2_1_good_HC_transitions
    [z : LocalAssumptions (omitLengths (hcInputs b k w t h c v))]
    (d : Edges (inputs b k w t h c)) :
    ConclusionAt (onWall b k w) (differential b k w t) (weak b k w h) c k
      (z := recover b k w t h c v (from_edges z d)) :=
  theorem_2_1_good_HC b k w t h c v (z := from_edges z d)

end BMSZ.Theory.GoodIntegral.Actual.GoodRows
