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

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

open WavefrontRow.Incidence.Germs
open WavefrontRow.Incidence.Germs.Column
variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
    (c : CycleDataAt b hAtlas t h) (w : ClassicalAt b hAtlas t h)
variable (r : FactorModels (ordinaryList b hAtlas t h c w))

/-- List only the asymptotic formulas for the two fixed families.
The bound on the source distribution is derived from regularity. -/
abbrev expansionList : LocalData :=
  {factorList b hAtlas t h c w r with
    germs := ∅
    expansionModels := flagGerms b hAtlas t h c w }

theorem expansion_domains :
    (∀ L G : Type, ∀ [_root_.Group L] [_root_.Group G],
      (expansionList b hAtlas t h c w r).traceModels L G = ∅) ∧
    (expansionList b hAtlas t h c w r).germs = ∅ ∧
    (expansionList b hAtlas t h c w r).topFamilies = ∅ ∧
    (expansionList b hAtlas t h c w r).nuclearModels = ∅ ∧
    (expansionList b hAtlas t h c w r).kernelProblems = ∅ ∧
    (expansionList b hAtlas t h c w r).expansionModels = flagGerms b hAtlas t h c w :=
  ⟨fun _ _ _ _ ↦ rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem expansion_iff (v : LocalData.RegularTraceOn (factorList b hAtlas t h c w r)) :
    LocalData.ExpansionsOn (expansionList b hAtlas t h c w r) ↔
      LocalData.AsymptoticsOn (ordinaryList b hAtlas t h c w) := by
  have hflag := flag_expansions_iff b hAtlas t h c w
    (fun Q hQ ↦ v Q (.inl (.inr hQ)))
  constructor
  · intro a R e
    exact Or.elim e False.elim (hflag.mpr a R)
  intro a
  exact hflag.mp (fun R hR ↦ a R (.inr hR))

theorem expansion_recover [hr : Fact (LocalData.RegularTraceOn (factorList b hAtlas t h c w r))]
    [hx : Fact (LocalData.ExpansionsOn (expansionList b hAtlas t h c w r))] :
    Fact (LocalData.TopWavefrontOn (familyList b hAtlas t h (actualChoices b) c)) :=
  factor_recover b hAtlas t h c w r (ha := ⟨(expansion_iff b hAtlas t h c w r hr.out).mp hx.out⟩)

end BMSZ.Theory.GoodIntegral.Actual
