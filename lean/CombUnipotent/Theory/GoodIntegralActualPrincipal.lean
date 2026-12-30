import CombUnipotent.Theory.SiegelBoundsAll
import CombUnipotent.Theory.GoodIntegralOscillatorCWRaw
import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedComparison
import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedList
import CombUnipotent.Theory.GoodIntegralOscillatorCWRegistry
import CombUnipotent.Theory.GoodIntegralActualAmbient
import CombUnipotent.Theory.GoodIntegralOscillatorTubeComplete
import CombUnipotent.Theory.SiegelLengthOnGroup
import CombUnipotent.Theory.GoodIntegralOscillatorSmallDRallis

/-! # Comparison from ordinary Howe theory and ambient characters -/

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

variable [LocalAssumptions (core D)]

open SiegelRegistered (endpoint)
open GoodIntegral.OscillatorChoice.Rallis.CW

/-- At these two size-two rows the transition formulas were evaluated
on the actual matrices. No length theorem is required there. -/
def linearEndpoint (P : ClassicalGroup.Family.SiegelProblem) : Prop :=
  (P.s = .Cstar ∨ P.s = .D) ∧ P.xs.sum = 2

/-- Historical index set for the optional orthogonal transition criterion. -/
def NeedsLength (P : ClassicalGroup.Family.SiegelProblem) : Prop :=
  (P.s = .B ∨ P.s = .D) ∧ ¬ linearEndpoint P

theorem orthogonal_only {P : ClassicalGroup.Family.SiegelProblem} (h : NeedsLength P) :
    P.s = .B ∨ (P.s = .D ∧ P.xs.sum ≠ 2) := by
  rcases h.1 with e | e
  · exact .inl e
  exact .inr ⟨e,fun v ↦ h.2 ⟨.inr e,v⟩⟩

theorem nonorthogonal_bounds (P : ClassicalGroup.Family.SiegelProblem)
    (h : ¬ (P.s = .B ∨ P.s = .D)) : SiegelLength.Bounds P := by
  by_cases hc : P.s = .Cstar
  · exact OscillatorChoice.Rallis.Tube.complete_bounds _ hc
  apply SiegelGeneration.bounds
  cases e : P.s <;> simp_all

/-- The doubled group is independent of both the oscillator test
witness and the chosen flag in the induction program. -/
def doubledDomain : Set ClassicalGroup :=
  {R | ∃ i, Images.doubledGroup b i = R}

omit [LocalAssumptions (core D)] in
theorem doubled_eq :
    doubledDomain b = {R | ∃ i, (actualChoices b i).problem.R = R} := rfl

/-- The ordinary character spaces on these groups.
The scalar rows are retained only as indices for the optional criterion. -/
def principalIndex : LocalData where
  principalGroups := {R | ∃ i, (actualChoices b i).problem.R = R}
  scalarSeries := {P | (∃ i, (actualChoices b i).problem = P) ∧ NeedsLength P}

def principalList : LocalData := Images.Ordinary.onAmbients (principalIndex b)

omit [LocalAssumptions (core D)] in
theorem no_linear_length {P : ClassicalGroup.Family.SiegelProblem} (e : linearEndpoint P) :
    P ∉ (principalList b).scalarSeries := fun h ↦ h.2.2 e

omit [LocalAssumptions (core D)] in
theorem no_tube_length {P : ClassicalGroup.Family.SiegelProblem} (e : P.s = .Cstar) :
    P ∉ (principalList b).scalarSeries := by
  intro h
  simpa [e] using h.2.1

omit [LocalAssumptions (core D)] in
theorem no_endpoint_length {P : ClassicalGroup.Family.SiegelProblem} (e : endpoint P) :
    P ∉ (principalList b).scalarSeries := no_linear_length b ⟨.inl e.1,e.2⟩

omit [LocalAssumptions (core D)] in
theorem principal_pair_iff :
    LocalAssumptions (principalList b) ↔ ∀ i,
      Images.Ordinary.OnGroup (actualChoices b i).problem.R := by
  rw [principalList,Images.Ordinary.onAmbients_iff]
  refine ⟨fun a i ↦ a.2 _ ⟨i,rfl⟩,fun h ↦ ⟨{ __ := vacant },?_⟩⟩
  rintro _ ⟨i,rfl⟩
  exact h i

omit [LocalAssumptions (core D)] in
theorem principal_iff :
    LocalAssumptions (principalList b) ↔ ∀ i,
      (Images.Ordinary.characters (actualChoices b i).problem.R).Independent := by
  rw [principal_pair_iff]
  exact ⟨fun h i ↦ (h i).1, fun h i ↦ ⟨h i,Images.Ordinary.automatic_additive _⟩⟩

omit [LocalAssumptions (core D)] in
theorem of_groups (h : ∀ R ∈ doubledDomain b, (Images.Ordinary.characters R).Independent) :
    LocalAssumptions (principalList b) :=
  (principal_iff b).mpr fun i ↦ h _ ⟨i,rfl⟩

variable [p : LocalAssumptions (principalList b)]

omit [LocalAssumptions (core D)] in
omit p in
theorem verified_group (i : Index (forms b).stages) :
    let P := (actualChoices b i).problem
    Images.Ordinary.characters P.R ∈ (principalList b).characters P.R.G ∧
    SiegelLength.Bounds P :=
  ⟨.inr (.actual _ ⟨i,rfl⟩),SiegelLength.bounds_all _⟩

include p
omit [LocalAssumptions (core D)] in
theorem from_group (i : Index (forms b).stages) : (actualChoices b i).problem.Rallis :=
  Images.Ordinary.comparison (D := principalList b) (actualChoices b i).problem
    (verified_group b i).1 (lower_models b _ i)

omit [LocalAssumptions (core D)] in
theorem endpoint_group (i : Index (forms b).stages) :
    endpoint (actualChoices b i).problem →
      SiegelRegistered.EndpointData (actualChoices b i).problem :=
  fun _ ↦ .inr (Images.Ordinary.closed_upper (D := principalList b)
    (actualChoices b i).problem (verified_group b i).1)

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))

omit [LocalAssumptions (core D)] in
theorem group_comparison (i : Index (forms b).stages) :
    Compared (base b hAtlas t h (actualChoices b) i) (actualChoices b i).u :=
  comparison_of_endpoint b hAtlas t h _ i (endpoint_group b i)

variable [a : LocalAssumptions (SiegelCriterion.empty (scope b hAtlas t h (actualChoices b)))]

omit [LocalAssumptions (core D)] in
include a in
theorem by_groups :
    LocalAssumptions (SiegelRegistered.trim (scope b hAtlas t h (actualChoices b))) := by
  refine {a with rallis := ?_}
  intro P hP
  obtain ⟨⟨i,rfl⟩,_⟩ := (SiegelRegistered.trim_mem _ _).mp hP
  exact from_group b i

omit [LocalAssumptions (core D)] in
omit p a in
theorem empty_comparisons :
    (core D).siegel = ∅ ∧ (principalList b).siegel = ∅ ∧
    (SiegelCriterion.empty (scope b hAtlas t h (actualChoices b))).siegel = ∅ :=
  ⟨rfl,rfl,rfl⟩

omit [LocalAssumptions (core D)] in
omit p a in
theorem no_other_groups :
    (core D).principalGroups = ∅ ∧
    (SiegelCriterion.empty (scope b hAtlas t h (actualChoices b))).principalGroups = ∅ :=
  ⟨rfl,rfl⟩

omit [LocalAssumptions (core D)] in
omit p a in
theorem no_other_lengths :
    (core D).scalarSeries = ∅ ∧
    (SiegelCriterion.empty (scope b hAtlas t h (actualChoices b))).scalarSeries = ∅ :=
  ⟨rfl,rfl⟩

end BMSZ.Theory.GoodIntegral.Actual
