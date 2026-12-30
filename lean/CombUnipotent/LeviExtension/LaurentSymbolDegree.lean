import CombUnipotent.LeviExtension.LaurentCoefficientConstant

/-! # Remove the coefficient equivalence from the given coefficient identity -/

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

/-- Remove the coefficient equivalence from the given coefficient identity. -/
theorem laurent_symbol_degree (hx : Mixed.OnSlice hE.adapted.space N) (l : Coordinate V) (g : G) (i : ℤ) (x : N) :
    (read l (laurentSymbol hE s N g) •
      (laurentCoefficientsComplex (Poly (middle Q E)) N).symm (Finsupp.single i x)) =
      (laurentCoefficientsComplex (Poly (middle Q E)) N).symm
          (Finsupp.single (i + 1) (l ((s.rep g).conj (grading hE)) • x)) +
        (laurentCoefficientsComplex (Poly (middle Q E)) N).symm
          (Finsupp.single i
            (read l (unitSymbol hE s N g) • x - l ((s.rep g).conj (grading hE)) • x)) := by
  apply (laurentCoefficientsComplex (Poly (middle Q E)) N).injective
  simpa only [map_add, (laurentCoefficientsComplex (Poly (middle Q E)) N).apply_symm_apply] using
    laurent_coefficient_constant hE s hx l g i x

end BMSZ.Theory.LeviExtension.Effective
