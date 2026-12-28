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

variable {D : LocalData} {M : Models} (b : Catalog D M)

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))

/-- The real character cycles are data on the available histories.
Proof irrelevance identifies the data for any two witnesses of the
preliminary local hypotheses. -/
abbrev CycleDataAt :=
  ∀ [LocalAssumptions (core b)] [LocalAssumptions (testList b)],
    CharacterCycles b t h (actualChoices b)

variable (c : CycleDataAt b t h)

open GoodIntegral.OscillatorChoice.Rallis.CW

/-- First form the lists on the chosen flags. At this step we use
neither a theorem on their entries nor a Siegel comparison. -/
def onFlags [LocalAssumptions (core b)] [LocalAssumptions (testList b)] : LocalData :=
  Images.Ordinary.onAmbients { SiegelCriterion.empty (scope b t h (actualChoices b)) with
    oscillatorTests := (testList b).oscillatorTests
    principalGroups := (principalList b).principalGroups
    scalarSeries := (principalList b).scalarSeries
    topFamilies := (familyList b t h (actualChoices b) c).topFamilies
    characterFamilies := (familyList b t h (actualChoices b) c).characterFamilies }

def appears (p : LocalData → Prop) : Prop :=
  ∃ (a : LocalAssumptions (core b)) (w : LocalAssumptions (@testList D M b a)),
    p (@onFlags D M b t h c a w)

/-- Form all domains before requesting the sole instance of
`LocalAssumptions`. The covering-pair list is indexed by the core
alone. Subsequent domains may use both preliminary witnesses. -/
def combinedList : LocalData :=
  Images.Ordinary.onAmbients { core b with
    oscillatorTests := {P | ∃ a : LocalAssumptions (core b),
      P ∈ (@testList D M b a).oscillatorTests}
    globalizations := {S | appears b t h c (fun l ↦ S ∈ l.globalizations)}
    orbitFrames := fun S ↦ {o | appears b t h c (fun l ↦ o ∈ l.orbitFrames S)}
    fullLifts := fun u ↦ {r | appears b t h c (fun l ↦ r ∈ l.fullLifts u)}
    principalGroups := doubledDomain b
    scalarSeries := {P | appears b t h c (fun l ↦ P ∈ l.scalarSeries)}
    topFamilies := {J | appears b t h c (fun l ↦ J ∈ l.topFamilies)}
    characterFamilies := {J | appears b t h c (fun l ↦ J ∈ l.characterFamilies)} }

/-- The core has no entries that require previously chosen flags. -/
theorem combined_core (z : LocalAssumptions (combinedList b t h c)) :
    LocalAssumptions (core b) where
  __ := z
  primitive := vacant.primitive
  przebinda := vacant.przebinda
  jointHowe := vacant.jointHowe
  smoothVectors := vacant.smoothVectors
  characterIndependent _ e := z.characterIndependent _ (.inl e)
  characterAdditive _ e := z.characterAdditive _ (.inl e)
  oscillatorModel := vacant.oscillatorModel
  familySchmidVilonen := vacant.familySchmidVilonen
  topWavefront := vacant.topWavefront

theorem combined_tests (z : LocalAssumptions (combinedList b t h c))
    [a : LocalAssumptions (core b)] : LocalAssumptions (testList b) where
  __ := vacant
  oscillatorModel P hP := z.oscillatorModel P ⟨a,hP⟩

variable [a : LocalAssumptions (core b)] [w : LocalAssumptions (testList b)]

theorem appears_iff (p : LocalData → Prop) :
    appears b t h c p ↔ p (onFlags b t h c) :=
  ⟨fun ⟨_,_,r⟩ ↦ r, fun r ↦ ⟨a,w,r⟩⟩

omit w in
theorem tests_iff_mem (P : OscillatorChoice.Rallis.Problem) :
    (∃ e : LocalAssumptions (core b), P ∈ (@testList D M b e).oscillatorTests) ↔
      P ∈ (testList b).oscillatorTests :=
  ⟨fun ⟨_,r⟩ ↦ r,fun r ↦ ⟨a,r⟩⟩

/-- Once both preliminary hypotheses hold, the domain computed before
the flags were chosen is exactly the one for the chosen flags. -/
theorem combined_eq : combinedList b t h c = onFlags b t h c := by
  unfold combinedList
  simp only [appears_iff b t h c,tests_iff_mem b,doubled_eq b]
  rfl

omit a w in
theorem no_comparison : (combinedList b t h c).siegel = ∅ := rfl

end BMSZ.Theory.GoodIntegral.Actual
