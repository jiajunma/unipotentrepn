import CombUnipotent.Theory.GoodIntegralActualRegularApplication
import CombUnipotent.Theory.WavefrontColumnTestSystems
import CombUnipotent.Theory.ParabolicTraceList

/-! # The measured theorem with no normalized induction character hypotheses -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate
attribute [local instance] SiegelRegistered.assumptions

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

open GoodSiegel _root_.ACResult
open SiegelRegistered (trim reduced)
open MixedParameter (Key)

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))

/-- Test data for the actual flags consist of two ordinary character
theories and a measure on the radical. -/
abbrev ClassicalAt :=
  ∀ [LocalAssumptions (core b)],
    ClassicalSystems b hAtlas t h (actualChoices b)

variable (c : CycleDataAt b hAtlas t h) (w : ClassicalAt b hAtlas t h)

def ordinaryTests : CharacterTests b hAtlas t h where
  tests := fun {_} ↦ ClassicalSystems.tests w
  averages := fun {_} ↦ ClassicalSystems.convention w

def ordinaryList : LocalData := regularList b hAtlas t h c (ordinaryTests b hAtlas t h w)

open CharacterSpace.Parabolic
variable (r : Realizations (ordinaryList b hAtlas t h c w))

/-- Replace all remaining ambient trace comparisons, including those
for mixed parabolic induction and standard presentations. -/
def groupList : LocalData := onGroups (ordinaryList b hAtlas t h c w) r

theorem groupList_domains :
    (∀ L G : Type, ∀ [_root_.Group L] [_root_.Group G],
      (groupList b hAtlas t h c w r).traceModels L G = ∅) ∧
    (groupList b hAtlas t h c w r).topFamilies = ∅ ∧
    (groupList b hAtlas t h c w r).nuclearModels = ∅ ∧
    (groupList b hAtlas t h c w r).kernelProblems = ∅ :=
  ⟨fun _ _ _ _ ↦ rfl,rfl,rfl,rfl⟩

theorem group_recover (z : LocalAssumptions (groupList b hAtlas t h c w r)) :
    LocalAssumptions (combinedList b hAtlas t h c) :=
  regular_recover b hAtlas t h c (ordinaryTests b hAtlas t h w)
    (CharacterSpace.Parabolic.recover (ordinaryList b hAtlas t h c w) r z)

theorem theorem_2_1_mixed_groups [a : LocalAssumptions (groupList b hAtlas t h c w r)] :
    MixedRows.Conclusion b hAtlas t h c (z := group_recover b hAtlas t h c w r a) :=
  MixedRows.theorem_2_1_mixed b hAtlas t h c (z := group_recover b hAtlas t h c w r a)

variable {xs : DualPart} {s : Kind} {z : Signs} {q : DualOrbit xs (root s)}

theorem theorem_2_1_at_groups [a : LocalAssumptions (groupList b hAtlas t h c w r)]
    (hz : Counting.Form xs s z)
    (d : AtOrbit b hAtlas t h c q z (localProof := group_recover b hAtlas t h c w r a)) :
    Application b hAtlas t h c hz d (localProof := group_recover b hAtlas t h c w r a) :=
  theorem_2_1_at b hAtlas t h c hz d (localProof := group_recover b hAtlas t h c w r a)

theorem theorem_2_1_at_groups_transitions [a : LocalAssumptions (omitLengths (groupList b hAtlas t h c w r))]
    (g : Edges (combinedList b hAtlas t h c)) (hz : Counting.Form xs s z)
    (d : AtOrbit b hAtlas t h c q z (localProof := group_recover b hAtlas t h c w r (from_edges a g))) :
    Application b hAtlas t h c hz d (localProof := group_recover b hAtlas t h c w r (from_edges a g)) :=
  theorem_2_1_at_groups b hAtlas t h c w r hz d (a := from_edges a g)

end BMSZ.Theory.GoodIntegral.Actual
