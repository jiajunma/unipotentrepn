import CombUnipotent.Theory.GoodIntegralActualIntegralPlan

/-! # One local domain for the classical inputs to the integral proof -/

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

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))

/-- The real character cycles are data on the available histories.
Proof irrelevance identifies the data for any two witnesses of the
preliminary local hypotheses. -/
abbrev CycleDataAt :=
  ∀ [LocalAssumptions (core b)],
    CharacterCycles b hAtlas t h (actualChoices b)

variable (c : CycleDataAt b hAtlas t h)

open GoodIntegral.OscillatorChoice.Rallis.CW

/-- First form the lists on the chosen flags. At this step we use
neither a theorem on their entries nor a Siegel comparison. -/
def onFlags [LocalAssumptions (core b)] : LocalData :=
  Images.Ordinary.onAmbients { SiegelCriterion.empty (scope b hAtlas t h (actualChoices b)) with
    principalGroups := (principalList b).principalGroups
    scalarSeries := (principalList b).scalarSeries
    topFamilies := (familyList b hAtlas t h (actualChoices b) c).topFamilies
    characterFamilies := (familyList b hAtlas t h (actualChoices b) c).characterFamilies }

def appears (p : LocalData → Prop) : Prop :=
  ∃ (a : LocalAssumptions (core b)),
    p (@onFlags D M b hAtlas t h c a)

/-- The only preliminary witness is the one that forms the core.
All subsequent domains are computed on the flags it determines. -/
def combinedList : LocalData :=
  Images.Ordinary.onAmbients { core b with
    globalizations := {S | appears b hAtlas t h c (fun l ↦ S ∈ l.globalizations)}
    orbitFrames := fun S ↦ {o | appears b hAtlas t h c (fun l ↦ o ∈ l.orbitFrames S)}
    fullLifts := fun u ↦ {r | appears b hAtlas t h c (fun l ↦ r ∈ l.fullLifts u)}
    principalGroups := doubledDomain b
    scalarSeries := {P | appears b hAtlas t h c (fun l ↦ P ∈ l.scalarSeries)}
    topFamilies := {J | appears b hAtlas t h c (fun l ↦ J ∈ l.topFamilies)}
    characterFamilies := {J | appears b hAtlas t h c (fun l ↦ J ∈ l.characterFamilies)} }

/-- The core has no entries that require previously chosen flags. -/
theorem combined_core (z : LocalAssumptions (combinedList b hAtlas t h c)) :
    LocalAssumptions (core b) where
  __ := z
  primitive := vacant.primitive
  przebinda := vacant.przebinda
  smoothVectors := vacant.smoothVectors
  characterIndependent _ e := z.characterIndependent _ (.inl e)
  characterAdditive _ e := z.characterAdditive _ (.inl e)
  familySchmidVilonen := vacant.familySchmidVilonen
  topWavefront := vacant.topWavefront

variable [a : LocalAssumptions (core b)]

theorem appears_iff (p : LocalData → Prop) :
    appears b hAtlas t h c p ↔ p (onFlags b hAtlas t h c) :=
  ⟨fun ⟨_,r⟩ ↦ r, fun r ↦ ⟨a,r⟩⟩

/-- With a witness for the core, the indexed domain is the one on the actual flags. -/
theorem combined_eq : combinedList b hAtlas t h c = onFlags b hAtlas t h c := by
  unfold combinedList
  simp only [appears_iff b hAtlas t h c,doubled_eq b]
  rfl

omit a in
theorem no_comparison : (combinedList b hAtlas t h c).siegel = ∅ := rfl

end BMSZ.Theory.GoodIntegral.Actual
