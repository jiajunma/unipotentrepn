import CombUnipotent.Theory.GoodIntegralActualRegistry

/-! # The combined assumptions are exactly the core and the three lists on the chosen flags -/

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

open GoodIntegral.OscillatorChoice.Rallis.CW

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v)) (c : CycleDataAt b hAtlas t h)

theorem without_factors (z : LocalAssumptions (combinedList b hAtlas t h c)) :
    LocalAssumptions (SiegelCriterion.empty (scope b hAtlas t h (actualChoices b))) where
  __ := z
  characterIndependent _ e := z.characterIndependent _ (.inl e)
  characterAdditive _ e := z.characterAdditive _ (.inl e)
  familySchmidVilonen := vacant.familySchmidVilonen
  topWavefront := vacant.topWavefront

theorem at_series (z : LocalAssumptions (combinedList b hAtlas t h c)) :
    LocalAssumptions (principalList b) := by
  rw [combinedList,Images.Ordinary.onAmbients_iff] at z
  exact (principal_pair_iff b).mpr fun i ↦ z.2 _ ⟨i,rfl⟩

theorem at_characters (z : LocalAssumptions (combinedList b hAtlas t h c)) :
    LocalAssumptions (familyList b hAtlas t h (actualChoices b) c) where
  __ := vacant
  familySchmidVilonen := z.familySchmidVilonen
  topWavefront := z.topWavefront

theorem single_iff :
    LocalAssumptions (combinedList b hAtlas t h c) ↔
    LocalAssumptions (SiegelCriterion.empty (scope b hAtlas t h (actualChoices b))) ∧
    LocalAssumptions (principalList b) ∧
    LocalAssumptions (familyList b hAtlas t h (actualChoices b) c) := by
  refine ⟨fun z ↦ ⟨without_factors b hAtlas t h c z,at_series b hAtlas t h c z,
    at_characters b hAtlas t h c z⟩,?_⟩
  rintro ⟨s,p,d⟩
  rw [combinedList,Images.Ordinary.onAmbients_iff]
  refine ⟨{ s with
    familySchmidVilonen := d.familySchmidVilonen
    topWavefront := d.topWavefront },?_⟩
  rintro _ ⟨i,rfl⟩
  exact (principal_pair_iff b).mp p i

end BMSZ.Theory.GoodIntegral.Actual
