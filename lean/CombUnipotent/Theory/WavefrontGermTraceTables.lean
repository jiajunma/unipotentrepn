import CombUnipotent.Theory.WavefrontGermTraceProblems

/-! # Exact registration of the two single-group models and the compact kernels -/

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

variable [LocalAssumptions (core b)]
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)
  (w : TestSystems b hAtlas t h F)
open WavefrontRow.Incidence.Germs

abbrev HaarSystems := ∀ z : Available b hAtlas t h F, ProductMeasure (F z.val).u (w z)

variable (μ : HaarSystems b hAtlas t h F w)

def traceSet : Set NuclearModel :=
  {Q | ∃ (z : Available b hAtlas t h F) (j : NaturalAt b hAtlas t h F z),
    sourceProblem (base b hAtlas t h F z.val) (F z.val).u z.prop (w z) (μ z) j = Q ∨
    targetProblem (base b hAtlas t h F z.val) (F z.val).u z.prop (w z) j = Q}

def kernelSet : Set KernelProblem :=
  {Q | ∃ (z : Available b hAtlas t h F) (j : NaturalAt b hAtlas t h F z),
    kernelProblem (base b hAtlas t h F z.val) (F z.val).u z.prop (w z) (μ z) j = Q}

theorem tables_iff :
    ((∀ Q ∈ traceSet b hAtlas t h F w μ, Q.Valid) ∧
      (∀ Q ∈ kernelSet b hAtlas t h F w μ, Q.Expanded)) ↔
    ∀ (z : Available b hAtlas t h F) (j : NaturalAt b hAtlas t h F z),
      SmoothTraces (base b hAtlas t h F z.val) (F z.val).u z.prop (w z) (μ z) j := by
  constructor
  · rintro ⟨tr,ex⟩ z j
    exact (traces_iff _ _ _ _ _ _).mpr
      ⟨tr _ ⟨z,j,Or.inl rfl⟩, tr _ ⟨z,j,Or.inr rfl⟩, ex _ ⟨z,j,rfl⟩⟩
  intro h
  constructor
  · rintro _ ⟨z,j,rfl|rfl⟩
    · exact (h z j).source
    exact (h z j).target
  rintro _ ⟨z,j,rfl⟩
  exact (h z j).expansion

theorem compact_of_tables (tr : ∀ Q ∈ traceSet b hAtlas t h F w μ, Q.Valid)
    (ex : ∀ Q ∈ kernelSet b hAtlas t h F w μ, Q.Expanded) :
    CompactTraces b hAtlas t h F w :=
  fun z ↦ ⟨μ z,(tables_iff b hAtlas t h F w μ).mp ⟨tr,ex⟩ z⟩

theorem formula_of_tables (tr : ∀ Q ∈ traceSet b hAtlas t h F w μ, Q.Valid)
    (ex : ∀ Q ∈ kernelSet b hAtlas t h F w μ, Q.Expanded)
    (c : CharacterCycles b hAtlas t h F) :
    ∀ R ∈ germSet b hAtlas t h F c w, R.p.Formula :=
  induced_formula b hAtlas t h F c w (compact_of_tables b hAtlas t h F w μ tr ex)

end BMSZ.Theory.GoodIntegral.Actual
