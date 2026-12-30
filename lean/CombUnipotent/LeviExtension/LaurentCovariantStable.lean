import CombUnipotent.LeviExtension.StableFunctionEntry
import CombUnipotent.LeviExtension.LaurentCovariantEntry
import CombUnipotent.LeviExtension.LaurentCovariantForward
import CombUnipotent.LeviExtension.LaurentCovariantBackward
import CombUnipotent.LeviExtension.LaurentCoefficientsComplex

/-! # The Laurent target is stable on M -/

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

/-- The Laurent target is stable on M. -/
theorem laurent_covariant_stable
    (F : Submodule (orbitAlgebra s (grading hE)) (G → N))
    (M : Submodule (orbitAlgebra s (grading hE)) (G → laurentValues (Poly (middle Q E)) N))
    (J : ↥M ≃ₗ[ℂ] (ℤ →₀ ↥F))
    (hJ : ∀ (i : ℤ) (f : ↥F) (g : G),
      (J.symm (Finsupp.single i f)).val g =
        (laurentCoefficientsComplex (Poly (middle Q E)) N).symm
          (Finsupp.single i (f.val g)))
    (hx : Mixed.OnSlice hE.adapted.space N)
    (hs : ClassicalCover s)
    (hu : ∀ b : unitRing hE s N, ∀ x ∈ F, b.val • x ∈ F) :
    ∀ b : laurentRing hE s N, ∀ x ∈ M, b.val • x ∈ M := by
  refine stable_function_entry (F := M)
    (u := laurentSymbol hE s N)
    (c := (T (1 : ℤ) : punctured (Poly (middle Q E)) N))
    (d := (T (-1 : ℤ) : punctured (Poly (middle Q E)) N)) ?_ ?_ ?_
  · exact laurent_covariant_entry hE s F M J hJ hx hs hu
  · exact laurent_covariant_forward hE s F M J hJ
  · exact laurent_covariant_backward hE s F M J hJ

end BMSZ.Theory.LeviExtension.Effective
