import CombUnipotent.Theory.GoodDoubleMomentUniform

/-! # Haar integrals for a fixed main or residual diagram -/

noncomputable section

namespace BMSZ.Theory.GoodDoubleMoment
open Analysis
open Analysis.SectionTen.InductionStep
open Analysis.RootDensity Analysis.QuotientDual
open Analysis.Symplectic Analysis.Heisenberg
open Analysis.Positive Analysis.ActualMargins
open MeasureTheory
open scoped Classical

open Symplectic.Two
variable {S A U R : ClassicalGroup} {l m n : ℕ} (d : ClassicalGroup.Diagram S A U R l m n)
    (χ : UnitaryCharacter A.G)
    {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E]
    [PolynormableSpace ℂ E] [FirstCountableTopology E]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V} {μ : ℝ}

/-- An actual integral exists. Every realization has absolute moments on all
slices, both orders of integration, and the same limit on bounded sets. -/
def ControlledDiagram (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V) (μ : ℝ) : Prop :=
  Nonempty (d.Integrals χ π J μ) ∧
    ∀ Z : d.Integrals χ π J μ, OnRegion Z ∧ BothOrders Z ∧ UniformLimit Z

theorem diagram_of_weights
    (h : ∀ θ φ, Region θ φ → Applies d χ π J μ θ φ) : ControlledDiagram d χ π J μ := by
  refine ⟨(h 0 0 ⟨le_rfl,le_rfl,by norm_num⟩).1,fun Z ↦ ?_⟩
  have w : OnRegion Z := fun θ φ v ↦ (h θ φ v).2 Z
  exact ⟨w,w.orders Z,w.uniform_limit Z⟩

end BMSZ.Theory.GoodDoubleMoment
