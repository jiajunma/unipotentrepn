import CombUnipotent.LeviExtension.LaurentExtendedParameterKernel
import CombUnipotent.LeviExtension.SectionCoefficientDifference
import CombUnipotent.LeviExtension.LaurentActionParameter
import CombUnipotent.LeviExtension.LaurentSectionEvaluation
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.SectionCoefficientAction
import CombUnipotent.LeviExtension.LaurentCoefficientsComplex

/-! # Evaluation kernels lie in the Laurent fibre relations -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Field Ω] [Algebra ℂ Ω]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]
    {H : Subgroup G}

attribute [local instance] coeffModule
open LaurentPolynomial

/-- Evaluation kernels lie in the Laurent fibre relations. -/
theorem laurent_evaluation_parameter_kernel
    (F : Submodule (orbitAlgebra s (grading hE)) (G → N))
    (M : Submodule (orbitAlgebra s (grading hE)) (G → laurentValues (Poly (middle Q E)) N))
    (J : ↥M ≃ₗ[ℂ] (ℤ →₀ ↥F))
    (hJ : ∀ (i : ℤ) (f : ↥F) (g : G), (J.symm (Finsupp.single i f)).val g = (laurentCoefficientsComplex (Poly (middle Q E)) N).symm (Finsupp.single i (f.val g)))
    (hm : ∀ b : laurentRing hE s N, ∀ x ∈ M, b.val • x ∈ M)
    (u₀ : Ω ⊗[ℂ] End ℂ V)
    (c : Ω)
    (hc : c ≠ 0) :
    LinearMap.ker (laurentSectionEvaluation (M := ↥M) (F := ↥F) Ω J c) ≤ sectionFibreRelations (laurentSymbol hE s N) (T 1) (T (-1)) M hm u₀ c := by
  let L₀ : End ℂ ↥M :=
    sectionCoefficientAction (laurentSymbol hE s N) (T 1) (T (-1)) M hm none
  have hL₀ : ∀ (i : ℤ) (f : ↥F),
      L₀ (J.symm (Finsupp.single i f)) =
        J.symm (Finsupp.single (i + 1) f) := by
    intro i f
    simpa [L₀] using
      (laurent_action_parameter (hE := hE) (s := s) (F := F) (M := M)
        (J := J) (hJ := hJ) (hm := hm) i f)
  let D : End Ω (Ω ⊗[ℂ] ↥M) :=
    L₀.baseChange Ω - c • (LinearMap.id : End Ω (Ω ⊗[ℂ] ↥M))
  have hker := laurent_extended_parameter_kernel
    (Ω := Ω) (M := ↥M) (F := ↥F) (e := J) (T := L₀)
    (hT := hL₀) (c := c) (hc := hc)
  have hker' :
      LinearMap.ker (laurentSectionEvaluation (M := ↥M) (F := ↥F) Ω J c) =
        LinearMap.range D := by
    simpa [D, laurentSectionEvaluation] using hker
  intro z hz
  have hz' : z ∈ LinearMap.range D := by
    rw [← hker']
    exact hz
  obtain ⟨y, hy⟩ := hz'
  have hmem' : (L₀.baseChange Ω) y - c • y ∈
      sectionFibreRelations (laurentSymbol hE s N) (T 1) (T (-1)) M hm u₀ c := by
    simpa [L₀, totalValue] using
      (section_coefficient_difference
        (u := laurentSymbol hE s N) (c := T 1) (d := T (-1))
        (F := M) (h := hm) (i := none) (u₀ := u₀) (c₀ := c) (x := y))
  have hz_eq : z = (L₀.baseChange Ω) y - c • y := by
    simpa [D] using hy.symm
  rw [hz_eq]
  exact hmem'

end BMSZ.Theory.LeviExtension.Effective
