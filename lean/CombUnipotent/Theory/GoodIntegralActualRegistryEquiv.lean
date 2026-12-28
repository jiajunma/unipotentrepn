import CombUnipotent.Theory.GoodIntegralActualRegistry

/-! # The combined assumptions are exactly the five separate lists -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate

variable {D : LocalData} {M : Models} (b : Catalog D M)

open GoodIntegral.OscillatorChoice.Rallis.CW

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v)) (c : CycleDataAt b t h)
variable [a : LocalAssumptions (core b)] [w : LocalAssumptions (testList b)]

theorem without_factors (z : LocalAssumptions (onFlags b t h c)) :
    LocalAssumptions (SiegelCriterion.empty (scope b t h (actualChoices b))) where
  __ := z
  characterIndependent _ e := z.characterIndependent _ (.inl e)
  characterAdditive _ e := z.characterAdditive _ (.inl e)
  oscillatorModel := vacant.oscillatorModel
  familySchmidVilonen := vacant.familySchmidVilonen
  topWavefront := vacant.topWavefront

theorem at_series (z : LocalAssumptions (onFlags b t h c)) :
    LocalAssumptions (principalList b) := by
  rw [onFlags,Images.Ordinary.onAmbients_iff] at z
  exact (principal_pair_iff b).mpr fun i ↦ z.2 _ ⟨i,rfl⟩

theorem at_characters (z : LocalAssumptions (onFlags b t h c)) :
    LocalAssumptions (familyList b t h (actualChoices b) c) where
  __ := vacant
  familySchmidVilonen := z.familySchmidVilonen
  topWavefront := z.topWavefront

theorem on_flags_iff :
    LocalAssumptions (onFlags b t h c) ↔
    LocalAssumptions (SiegelCriterion.empty (scope b t h (actualChoices b))) ∧
    LocalAssumptions (principalList b) ∧
    LocalAssumptions (familyList b t h (actualChoices b) c) := by
  refine ⟨fun z ↦ ⟨without_factors b t h c z,at_series b t h c z,
    at_characters b t h c z⟩,?_⟩
  rintro ⟨s,p,d⟩
  rw [onFlags,Images.Ordinary.onAmbients_iff]
  refine ⟨{ s with
    oscillatorModel := w.oscillatorModel
    familySchmidVilonen := d.familySchmidVilonen
    topWavefront := d.topWavefront },?_⟩
  rintro _ ⟨i,rfl⟩
  exact (principal_pair_iff b).mp p i

omit a w in
theorem single_iff :
    LocalAssumptions (combinedList b t h c) ↔
      ∃ k : LocalAssumptions (core b),
      letI := k
      ∃ v : LocalAssumptions (testList b),
      letI := v
      LocalAssumptions (SiegelCriterion.empty (scope b t h (actualChoices b))) ∧
      LocalAssumptions (principalList b) ∧
      LocalAssumptions (familyList b t h (actualChoices b) c) := by
  constructor
  · intro z
    let k := combined_core b t h c z
    let v := combined_tests b t h c z
    refine ⟨k,v,(on_flags_iff b t h c).mp ?_⟩
    rwa [← combined_eq]
  rintro ⟨k,v,H⟩
  let _ := k
  let _ := v
  rw [combined_eq]
  exact (on_flags_iff b t h c).mpr H

end BMSZ.Theory.GoodIntegral.Actual
