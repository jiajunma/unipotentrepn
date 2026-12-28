import CombUnipotent.Theory.GoodIntegralActualSingle
import CombUnipotent.Theory.SiegelTubeAll

/-! # The integral proof from compact labels and adjacent transitions -/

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

open ClassicalGroup.Family (SiegelProblem)

/-- Retain every domain of external theorems except the scalar length bounds. -/
def omitLengths (E : LocalData) : LocalData := {E with scalarSeries := ∅}

theorem without_lengths {E : LocalData} (z : LocalAssumptions E) :
    LocalAssumptions (omitLengths E) where
  __ := z
  principalLength := vacant.principalLength

theorem lengths_iff (E : LocalData) :
    LocalAssumptions E ↔ LocalAssumptions (omitLengths E) ∧
      ∀ P ∈ E.scalarSeries, SiegelScope.LocalLength P := by
  refine ⟨fun z ↦ ⟨without_lengths z,fun P hp ↦
    (SiegelScope.local_iff P).mpr (z.principalLength P hp)⟩,?_⟩
  rintro ⟨a,d⟩
  exact {a with principalLength := fun P hp ↦ (SiegelScope.local_iff P).mp (d P hp)}

/-- A sufficient condition involves only compact spaces and their first variations. -/
def Edges (E : LocalData) : Prop :=
  ∀ P ∈ E.scalarSeries, SiegelTube.AllRows.Data P

theorem from_edges {E : LocalData} (z : LocalAssumptions (omitLengths E))
    (d : Edges E) : LocalAssumptions E :=
  (lengths_iff E).mpr ⟨z,fun P hP ↦ SiegelTube.AllRows.local_length P (d P hP)⟩

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v)) (c : CycleDataAt b t h)

theorem edges_iff [LocalAssumptions (core b)] [LocalAssumptions (testList b)] :
    Edges (combinedList b t h c) ↔ ∀ i,
      let P := (actualChoices b i).problem
      NeedsLength P → SiegelTube.AllRows.Data P := by
  rw [combined_eq]
  refine ⟨fun d i e ↦ d _ ⟨⟨i,rfl⟩,e⟩,?_⟩
  rintro d _ ⟨⟨i,rfl⟩,e⟩
  exact d i e

theorem excludes_linear {P : SiegelProblem} (e : linearEndpoint P) :
    P ∉ (combinedList b t h c).scalarSeries := by
  rintro ⟨_,_,hp⟩
  exact hp.2.2 e

theorem excludes_tube {P : SiegelProblem} (e : P.s = .Cstar) :
    P ∉ (combinedList b t h c).scalarSeries := by
  rintro ⟨_,_,hp⟩
  simpa [e] using hp.2.1

theorem scalar_support {P : SiegelProblem} (hp : P ∈ (combinedList b t h c).scalarSeries) :
    P.s = .B ∨ (P.s = .D ∧ P.xs.sum ≠ 2) := by
  obtain ⟨_,_,e⟩ := hp
  exact orthogonal_only e.2

theorem no_length_or_comparison :
    (omitLengths (combinedList b t h c)).scalarSeries = ∅ ∧
      (omitLengths (combinedList b t h c)).siegel = ∅ := ⟨rfl,rfl⟩

/-- The single-instance theorem with length bounds replaced by local
compact type and transition data on the rows still requiring a scalar bound. -/
theorem theorem_2_1_transitions
    [a : LocalAssumptions (omitLengths (combinedList b t h c))]
    (d : Edges (combinedList b t h c)) :
    let z := from_edges a d
    let _ := combined_core b t h c z
    let _ := combined_tests b t h c z
    let r := selected_lists b t h c
    let _ := without_factors b t h c r
    let _ := at_series b t h c r
    let _ := at_characters b t h c r
    let F := actualChoices b
    let _ := by_groups b t h
    let e := Assembly.of_all_characters b t h F (endpoint_group b) (on_families b t h c)
    UpperHaar b ∧ (∀ i, LowerHaar (F i).problem) ∧ (∀ i, (F i).problem.Rallis) ∧
    e.Measured b t h F ∧ e.Conclusion b t h F := by
  let _ := from_edges a d
  exact theorem_2_1_local b t h c

end BMSZ.Theory.GoodIntegral.Actual
