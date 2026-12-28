import CombUnipotent.Theory.GoodIntegralActualByGroup
import CombUnipotent.Theory.GoodIntegralActualFamilies
import CombUnipotent.Theory.GoodIntegralGeneratedNative

/-! # From real character cycles of the constructed sections to classification -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate
open SiegelRegistered (reduced)
attribute [local instance] SiegelRegistered.assumptions

variable {D : LocalData} {M : Models} (b : Catalog D M)

variable [LocalAssumptions (core b)] [LocalAssumptions (testList b)]
  [LocalAssumptions (principalList b)]
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  [LocalAssumptions (SiegelCriterion.empty (scope b t h (actualChoices b)))]

/-- The open orbit quotient and the smaller theta terms give good filtrations
on the prescribed family, without a separate support or filtration input. -/
theorem all_good (z : Available b t h (actualChoices b)) :
    GoodAt b t h (actualChoices b) z := by
  let _ := by_groups b t h
  let F := actualChoices b
  let i := z.val
  let A := (forms b).stages.obj i.p.tail
  have hv : GoodDirections.Full A.toClassicalGroup A.dirs :=
    (lie b t).velocities _ _ (parameter i.p.tail).valid
  have hc : GoodGrowth.CompactTopology A :=
    GoodSobolev.topology_of_globalization ((lie b t).velocities.painted i.p.tail)
      (LocalAssumptions.globalization (D := reduced (scope b t h F)) A ⟨_,i.p.tail,rfl⟩)
  exact NativeFiltration.all _ _ ((forms b).covers i.p.tail) ((forms b).cycles i.p.tail)
    hv hc (group_comparison b t h i) z.prop

variable (c : CharacterCycles b t h (actualChoices b))
  [LocalAssumptions (familyList b t h (actualChoices b) c)]

include c
theorem on_families (i : Index (forms b).stages) :
    CharacterInputs (base b t h (actualChoices b) i) (actualChoices b i).u
      ((forms b).covers i.p.tail) ((forms b).cycles i.p.tail) :=
  family_inputs b t h _ c (all_good b t h) i

/-- Exactly one top character identity for each natural extension.
The classification uses the integral produced on these flags. -/
theorem by_families :
    let F := actualChoices b
    let _ := by_groups b t h
    UpperHaar b ∧ (∀ i, LowerHaar (F i).problem) ∧ (∀ i, (F i).problem.Rallis) ∧
    (Assembly.of_all_characters b t h F (endpoint_group b)
      (on_families b t h c)).Conclusion b t h F :=
  by_characters b t h (on_families b t h c)

end BMSZ.Theory.GoodIntegral.Actual
