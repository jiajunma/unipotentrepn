import CombUnipotent.LeviExtension.SectionParameterResidual
import CombUnipotent.LeviExtension.LaurentActionParameter
import CombUnipotent.LeviExtension.LaurentSectionEvaluation
import CombUnipotent.LeviExtension.SectionCoefficientAction
import CombUnipotent.LeviExtension.LaurentCoefficientsComplex

/-! # The parameter shift and the section residual theorem give vanishing -/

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

/-- The parameter shift and the section residual theorem give vanishing. -/
theorem laurent_parameter_vanishes
    (F : Submodule (orbitAlgebra s (grading hE)) (G → N))
    (M : Submodule (orbitAlgebra s (grading hE)) (G → laurentValues (Poly (middle Q E)) N))
    (J : ↥M ≃ₗ[ℂ] (ℤ →₀ ↥F))
    (hJ : ∀ (i : ℤ) (f : ↥F) (g : G), (J.symm (Finsupp.single i f)).val g = (laurentCoefficientsComplex (Poly (middle Q E)) N).symm (Finsupp.single i (f.val g)))
    (hm : ∀ b : laurentRing hE s N, ∀ x ∈ M, b.val • x ∈ M)
    (c : Ω) (hc : c ≠ 0) {Z : Type} [AddCommGroup Z] [Module Ω Z]
    (e₀ : (Ω ⊗[ℂ] ↥F) →ₗ[Ω] Z) :
    ∀ (x : Ω ⊗[ℂ] ↥M), (e₀.comp (laurentSectionEvaluation (M := ↥M) (F := ↥F) Ω J c)) ((sectionCoefficientAction (laurentSymbol hE s N) (T 1) (T (-1)) M hm none).baseChange Ω x - c • x) = 0 := by
  have hshift : ∀ (i : ℤ) (a : ↥F),
      sectionCoefficientAction (laurentSymbol hE s N) (T 1) (T (-1)) M hm none
          (J.symm (Finsupp.single i a)) =
        J.symm (Finsupp.single (i + 1) a) :=
    laurent_action_parameter (hE := hE) (s := s) (F := F) (M := M)
      (J := J) (hJ := hJ) (hm := hm)
  exact section_parameter_residual (Ω := Ω) (M := ↥M) (F := ↥F) (Z := Z)
    (e := J)
    (T := sectionCoefficientAction (laurentSymbol hE s N) (T 1) (T (-1)) M hm none)
    (hT := hshift) (c := c) (hc := hc) (f := e₀)

end BMSZ.Theory.LeviExtension.Effective
