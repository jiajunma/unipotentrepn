import CombUnipotent.Theory.GoodIntegralActualRegistryEquiv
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

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

open ClassicalGroup.Family (SiegelProblem)

/-- Forget the optional index set of transitions. -/
abbrev omitLengths (E : LocalData) : LocalData := {E with scalarSeries := ∅}

theorem length_bounds (E : LocalData) :
    ∀ P ∈ E.scalarSeries, SiegelScope.LocalLength P :=
  fun P _ ↦ (SiegelScope.local_iff P).mpr (SiegelLength.bounds_all P)

/-- A sufficient condition involves only compact spaces and their first variations. -/
def Edges (E : LocalData) : Prop :=
  ∀ P ∈ E.scalarSeries, SiegelTube.AllRows.Data P

theorem from_edges {E : LocalData} (d : Edges E) :
    ∀ P ∈ E.scalarSeries, SiegelScope.LocalLength P :=
  fun P hP ↦ SiegelTube.AllRows.local_length P (d P hP)

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v)) (c : CycleDataAt b hAtlas t h)

theorem edges_iff :
    Edges (combinedList b hAtlas t h c) ↔ ∀ i,
      let P := (actualChoices b i).problem
      NeedsLength P → SiegelTube.AllRows.Data P := by
  refine ⟨fun d i e ↦ d _ ⟨⟨i,rfl⟩,e⟩,?_⟩
  rintro d _ ⟨⟨i,rfl⟩,e⟩
  exact d i e

theorem excludes_linear {P : SiegelProblem} (e : linearEndpoint P) :
    P ∉ (combinedList b hAtlas t h c).scalarSeries := by
  rintro ⟨_,hp⟩
  exact hp.2 e

theorem excludes_tube {P : SiegelProblem} (e : P.s = .Cstar) :
    P ∉ (combinedList b hAtlas t h c).scalarSeries := by
  rintro ⟨_,hp⟩
  simpa [e] using hp.1

theorem scalar_support {P : SiegelProblem} (hp : P ∈ (combinedList b hAtlas t h c).scalarSeries) :
    P.s = .B ∨ (P.s = .D ∧ P.xs.sum ≠ 2) := by
  obtain ⟨_,e⟩ := hp
  exact orthogonal_only e

theorem no_length_or_comparison :
    (omitLengths (combinedList b hAtlas t h c)).scalarSeries = ∅ := rfl

end BMSZ.Theory.GoodIntegral.Actual
