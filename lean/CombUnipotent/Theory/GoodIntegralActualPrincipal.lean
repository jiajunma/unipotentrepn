import CombUnipotent.Theory.GoodIntegralActualAmbient
import CombUnipotent.Theory.SiegelLengthOnGroup

/-! # Closed images on the ambient groups and length bounds away from the endpoint -/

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

variable [LocalAssumptions (core b)] [LocalAssumptions (testList b)]

open SiegelRegistered (endpoint)
open GoodIntegral.OscillatorChoice.Rallis.CW (ClosedAt)

/-- Closed ranges are used on the ambient groups. Only flags outside
the rank-one exception require a scalar length bound. -/
def principalList : LocalData where
  principalGroups := {R | ∃ i, (actualChoices b i).problem.R = R}
  scalarSeries := {P | (∃ i, (actualChoices b i).problem = P) ∧ ¬ endpoint P}

theorem no_endpoint_length {P : ClassicalGroup.Family.SiegelProblem} (e : endpoint P) :
    P ∉ (principalList b).scalarSeries := fun h ↦ h.2 e

theorem principal_iff :
    LocalAssumptions (principalList b) ↔ ∀ i,
      let P := (actualChoices b i).problem
      ClosedAt P.R ∧ (¬ endpoint P → SiegelLength.Bounds P) := by
  constructor
  · intro a i
    exact ⟨a.closedRange _ ⟨i,rfl⟩,fun e ↦ a.principalLength _ ⟨⟨i,rfl⟩,e⟩⟩
  intro h
  refine {vacant with closedRange := ?_,principalLength := ?_}
  · rintro _ ⟨i,rfl⟩
    exact (h i).1
  rintro _ ⟨⟨i,rfl⟩,e⟩
  exact (h i).2 e

theorem of_groups (h : ∀ i, SiegelLength.OnGroup (actualChoices b i).problem) :
    LocalAssumptions (principalList b) :=
  (principal_iff b).mpr fun i ↦ ⟨(h i).1,fun _ ↦ SiegelLength.bounds_at _ (h i).2⟩

variable [p : LocalAssumptions (principalList b)]

include p
theorem verified_group (i : Index (forms b).stages) :
    let P := (actualChoices b i).problem
    ClosedAt P.R ∧ (¬ endpoint P → SiegelLength.Bounds P) := (principal_iff b).mp p i

theorem from_group (i : Index (forms b).stages) : (actualChoices b i).problem.Rallis := by
  obtain ⟨c,v⟩ := verified_group b i
  by_cases he : endpoint (actualChoices b i).problem
  · exact c.rank_one _ he.1 he.2
  exact SiegelLength.by_bounds_at _ c (v he) (lower_models b _ i)

theorem endpoint_group (i : Index (forms b).stages) :
    endpoint (actualChoices b i).problem →
      SiegelRegistered.EndpointData (actualChoices b i).problem :=
  fun _ ↦ .inr (verified_group b i).1

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))

theorem group_comparison (i : Index (forms b).stages) :
    Compared (base b t h (actualChoices b) i) (actualChoices b i).u :=
  comparison_of_endpoint b t h _ i (endpoint_group b i)

variable [a : LocalAssumptions (SiegelCriterion.empty (scope b t h (actualChoices b)))]

include a in
theorem by_groups :
    LocalAssumptions (SiegelRegistered.trim (scope b t h (actualChoices b))) := by
  refine {a with rallis := ?_}
  intro P hP
  obtain ⟨⟨i,rfl⟩,_⟩ := (SiegelRegistered.trim_mem _ _).mp hP
  exact from_group b i

omit p a in
theorem empty_comparisons :
    (core b).siegel = ∅ ∧ (testList b).siegel = ∅ ∧ (principalList b).siegel = ∅ ∧
    (SiegelCriterion.empty (scope b t h (actualChoices b))).siegel = ∅ :=
  ⟨rfl,rfl,rfl,rfl⟩

omit p a in
theorem no_other_groups :
    (core b).principalGroups = ∅ ∧ (testList b).principalGroups = ∅ ∧
    (SiegelCriterion.empty (scope b t h (actualChoices b))).principalGroups = ∅ ∧
    (principalList b).oscillatorTests = ∅ := ⟨rfl,rfl,rfl,rfl⟩

omit p a in
theorem no_other_lengths :
    (core b).scalarSeries = ∅ ∧ (testList b).scalarSeries = ∅ ∧
    (SiegelCriterion.empty (scope b t h (actualChoices b))).scalarSeries = ∅ :=
  ⟨rfl,rfl,rfl⟩

end BMSZ.Theory.GoodIntegral.Actual
