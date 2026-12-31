import CombUnipotent.Theory.GoodIntegralActualRegistry

/-! # Independence on the original and doubled groups -/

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

/-- On the chosen flags the two family tests run over exactly the
histories and filtrations used for the induced sections. -/
theorem on_flags_iff :
    LocalData.FamilySchmidVilonenOn (onFlags b hAtlas t h c) ∧
    LocalData.TopWavefrontOn (onFlags b hAtlas t h c) ↔
    ∀ (z : Available b hAtlas t h (actualChoices b))
      (f : GoodAt b hAtlas t h (actualChoices b) z),
      let J := onSections b hAtlas t h (actualChoices b) c z f
      J.SchmidVilonen ∧ WavefrontEquation J :=
  family_iff b hAtlas t h (actualChoices b) c

/-- The two stage predicates have exactly their original scope. The
family predicates use the chosen sections. The catalog hypotheses
are supplied separately on their original domains. -/
theorem single_iff :
    LocalData.PrimitiveOn (combinedList b hAtlas t h c) ∧
    LocalData.SmoothVectorsOn (combinedList b hAtlas t h c) ∧
    LocalData.FamilySchmidVilonenOn (combinedList b hAtlas t h c) ∧
    LocalData.TopWavefrontOn (combinedList b hAtlas t h c) ↔
    LocalData.PrimitiveOn (scope b hAtlas t h (actualChoices b)) ∧
    LocalData.SmoothVectorsOn (scope b hAtlas t h (actualChoices b)) ∧
    LocalData.FamilySchmidVilonenOn (familyList b hAtlas t h (actualChoices b) c) ∧
    LocalData.TopWavefrontOn (familyList b hAtlas t h (actualChoices b) c) :=
  Iff.rfl

/-- Extra ambient characters for the optional principal series comparison. -/
abbrev onDoubledGroups := Images.Ordinary.onAmbients
  { onFlags b hAtlas t h c with principalGroups := doubledDomain b }

theorem at_series (z : LocalData.CharacterIndependentOn (onDoubledGroups b hAtlas t h c)) :
    LocalData.CharacterIndependentOn (principalList b) := by
  rw [onDoubledGroups, Images.Ordinary.onAmbients_iff] at z
  exact (principal_pair_iff b).mpr fun i ↦ z.2 _ ⟨i,rfl⟩

theorem on_doubled_groups_iff :
    LocalData.CharacterIndependentOn (onDoubledGroups b hAtlas t h c) ↔
      LocalData.CharacterIndependentOn D ∧ LocalData.CharacterIndependentOn (principalList b) := by
  rw [onDoubledGroups, Images.Ordinary.onAmbients_iff, principal_pair_iff]
  constructor
  · exact fun z ↦ ⟨z.1, fun i ↦ z.2 _ ⟨i,rfl⟩⟩
  rintro ⟨a,p⟩
  refine ⟨a,?_⟩
  rintro _ ⟨i,rfl⟩
  exact p i

end BMSZ.Theory.GoodIntegral.Actual
