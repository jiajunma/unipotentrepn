import CombUnipotent.Theory.GoodIntegralActualFamilies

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

/-- No information about matrix powers enters this residual condition. -/
def ResidualGood : Prop :=
  ∀ z : Available b t h (actualChoices b),
    ((forms b).stages.obj z.val.p).sig.kind = .Cstar → GoodAt b t h (actualChoices b) z

theorem all_good (v : ResidualGood b t h) (z : Available b t h (actualChoices b)) :
    GoodAt b t h (actualChoices b) z := by
  let _ := by_groups b t h
  by_cases hn : ((forms b).stages.obj z.val.p).sig.kind = .Cstar
  · exact v z hn
  let F := actualChoices b
  let i := z.val
  let A := (forms b).stages.obj i.p.tail
  have hv : GoodDirections.Full A.toClassicalGroup A.dirs :=
    (lie b t).velocities _ _ (parameter i.p.tail).valid
  have hc : GoodGrowth.CompactTopology A :=
    GoodSobolev.topology_of_globalization ((lie b t).velocities.painted i.p.tail)
      (LocalAssumptions.globalization (D := reduced (scope b t h F)) A ⟨_,i.p.tail,rfl⟩)
  exact NativeFiltration.direct _ _ ((forms b).covers i.p.tail) ((forms b).cycles i.p.tail)
    hv hc (group_comparison b t h i) hn z.prop

variable (c : CharacterCycles b t h (actualChoices b))
  [LocalAssumptions (familyList b t h (actualChoices b) c)]

include c
theorem on_families (v : ResidualGood b t h) (i : Index (forms b).stages) :
    CharacterInputs (base b t h (actualChoices b) i) (actualChoices b i).u
      ((forms b).covers i.p.tail) ((forms b).cycles i.p.tail) :=
  family_inputs b t h _ c (all_good b t h v) i

/-- Exactly one top character identity for each natural extension.
The classification uses the integral produced on these flags. -/
theorem by_families (v : ResidualGood b t h) :
    let F := actualChoices b
    let _ := by_groups b t h
    UpperHaar b ∧ (∀ i, LowerHaar (F i).problem) ∧ (∀ i, (F i).problem.Rallis) ∧
    (Assembly.of_all_characters b t h F (endpoint_group b)
      (on_families b t h c v)).Conclusion b t h F :=
  by_characters b t h (on_families b t h c v)

end BMSZ.Theory.GoodIntegral.Actual
