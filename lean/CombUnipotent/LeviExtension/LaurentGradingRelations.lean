import CombUnipotent.LeviExtension.SectionGradingLaurent
import CombUnipotent.LeviExtension.LaurentExtendedVectorValue
import CombUnipotent.LeviExtension.LaurentEvaluationScalar
import CombUnipotent.LeviExtension.LaurentSectionEvaluation
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.LaurentCoefficientsComplex

/-! # The fibre relations follow by lifting and evaluation -/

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

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The fibre relations follow by lifting and evaluation. -/
theorem laurent_grading_relations
    (F : Submodule (orbitAlgebra s (grading hE)) (G → N))
    (M : Submodule (orbitAlgebra s (grading hE)) (G → laurentValues (Poly (middle Q E)) N))
    (J : ↥M ≃ₗ[ℂ] (ℤ →₀ ↥F))
    (hJ : ∀ (i : ℤ) (f : ↥F) (g : G), (J.symm (Finsupp.single i f)).val g = (laurentCoefficientsComplex (Poly (middle Q E)) N).symm (Finsupp.single i (f.val g)))
    (hm : ∀ b : laurentRing hE s N, ∀ x ∈ M, b.val • x ∈ M)
    (hx : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (c : Ω)
    (hc₀ : c ≠ 0)
    (y : Ω ⊗[ℂ] End ℂ (middle Q E))
    (hy : IsNilpotent y) :
    ∀ (i : V × V) (x : Ω ⊗[ℂ] ↥F),
      ((Algebra.lsmul ℂ ℂ ↥F (orbitPointEntry s (grading hE) i)).baseChange Ω) x ∈
        (sectionFibreRelations (laurentSymbol hE s N) (T 1) (T (-1)) M hm
          (c • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y) c).map
            (laurentSectionEvaluation (M := ↥M) (F := ↥F) Ω J c) := by
  intro i x
  obtain ⟨z, hz⟩ :=
    laurent_extended_vector_value (M := ↥M) (F := ↥F) Ω J c x
  have hz' : laurentSectionEvaluation (M := ↥M) (F := ↥F) Ω J c z = x := hz
  refine Submodule.mem_map.mpr
    ⟨((Algebra.lsmul ℂ ℂ ↥M (orbitPointEntry s (grading hE) i)).baseChange Ω) z, ?_, ?_⟩
  · exact section_grading_laurent hE s hx hn hc₀ y hy M hm i z
  · simpa only [hz'] using
      (laurent_evaluation_scalar hE s F M J hJ
        (orbitPointEntry s (grading hE) i) c z)

end BMSZ.Theory.LeviExtension.Effective
