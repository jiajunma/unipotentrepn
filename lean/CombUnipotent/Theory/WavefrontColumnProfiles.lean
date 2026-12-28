import CombUnipotent.Theory.DistributionCharacter

/-! # Compact admissibility and the two translation spaces -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

variable {K I : Type} [TopologicalSpace K]

def FiniteProfiles (F : I → K → ℂ) : Prop :=
  ∃ V : Submodule ℂ (K → ℂ), FiniteDimensional ℂ V ∧
    (∀ v ∈ V, Continuous v) ∧ ∀ i, F i ∈ V

def Bifinite {G : Type} [Group G] [TopologicalSpace G] (K : Subgroup G) (f : G → ℂ) : Prop :=
  FiniteProfiles (fun g ↦ fun k : K ↦ f (k.val⁻¹ * g)) ∧
    FiniteProfiles (fun g ↦ fun k : K ↦ f (g * k.val))

/-- Admissibility of the compact action in the matrix coefficient formulation.
A prescribed finite space of coefficient functions detects a finite space of vectors. -/
def Admissible {G : Type} [Group G] (K : Subgroup G) (ρ : Action G) : Prop :=
  ∀ V : Submodule ℂ (K → ℂ), FiniteDimensional ℂ V →
    ∃ Z : Submodule ℂ ρ.V, FiniteDimensional ℂ Z ∧
      ∀ y, (∀ L : ρ.V →L[ℂ] ℂ, (fun k : K ↦ L (ρ.act k.val y)) ∈ V) → y ∈ Z

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
