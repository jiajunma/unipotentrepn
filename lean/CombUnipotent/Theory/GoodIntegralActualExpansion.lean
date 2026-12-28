import CombUnipotent.Theory.GoodIntegralActualFactors
import CombUnipotent.Theory.GoodIntegralActualGermWindow

/-! # The integral theorem with just the two distributional expansions -/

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

variable {D : LocalData} {M : Models} (b : Catalog D M)

open WavefrontRow.Incidence.Germs
open WavefrontRow.Incidence.Germs.Column
variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
    (c : CycleDataAt b t h) (w : ClassicalAt b t h)
variable (r : FactorModels (ordinaryList b t h c w))

/-- List only the asymptotic formulas for the two fixed families.
The bound on the source distribution is derived from regularity. -/
def expansionList : LocalData :=
  {factorList b t h c w r with
    germs := ∅
    expansionModels := flagGerms b t h c w }

theorem expansion_domains :
    (∀ L G : Type, ∀ [_root_.Group L] [_root_.Group G],
      (expansionList b t h c w r).traceModels L G = ∅) ∧
    (expansionList b t h c w r).germs = ∅ ∧
    (expansionList b t h c w r).topFamilies = ∅ ∧
    (expansionList b t h c w r).nuclearModels = ∅ ∧
    (expansionList b t h c w r).kernelProblems = ∅ ∧
    (expansionList b t h c w r).siegel = ∅ ∧
    (expansionList b t h c w r).expansionModels = flagGerms b t h c w :=
  ⟨fun _ _ _ _ ↦ rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem expansion_iff :
    LocalAssumptions (expansionList b t h c w r) ↔
      LocalAssumptions (factorList b t h c w r) := by
  constructor
  · intro a
    refine {a with expansions := vacant.expansions,asymptotics := ?_}
    have v := (flag_expansions_iff b t h c w
      (fun Q hQ ↦ a.regularTrace Q (.inl (.inr hQ)))).mpr a.expansions
    exact fun R e ↦ Or.elim e False.elim (v R)
  intro a
  refine {a with asymptotics := vacant.asymptotics,expansions := ?_}
  exact (flag_expansions_iff b t h c w
    (fun Q hQ ↦ a.regularTrace Q (.inl (.inr hQ)))).mp
      (fun R hR ↦ a.asymptotics R (.inr hR))

theorem expansion_recover (a : LocalAssumptions (expansionList b t h c w r)) :
    LocalAssumptions (combinedList b t h c) :=
  factor_recover b t h c w r ((expansion_iff b t h c w r).mp a)

theorem expansion_simple :
    LocalAssumptions (expansionList b t h c w r) ↔
    LocalAssumptions (upperList b (expansionList b t h c w r)) ∧ SmallerSimple b :=
  upper_iff b rfl

end BMSZ.Theory.GoodIntegral.Actual
