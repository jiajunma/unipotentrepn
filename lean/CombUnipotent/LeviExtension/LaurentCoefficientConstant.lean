import CombUnipotent.LeviExtension.LaurentCoefficientSymbol

/-! # The unit action supplies the remaining constant-coefficient term -/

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

/-- The unit action supplies the remaining constant-coefficient term. -/
theorem laurent_coefficient_constant (hx : Mixed.OnSlice hE.adapted.space N) (l : Coordinate V) (g : G) (i : ℤ) (x : N) :
    laurentCoefficientsComplex (Poly (middle Q E)) N
        (read l (laurentSymbol hE s N g) •
          (laurentCoefficientsComplex (Poly (middle Q E)) N).symm (Finsupp.single i x)) =
      Finsupp.single (i + 1) (l ((s.rep g).conj (grading hE)) • x) +
        Finsupp.single i
          (read l (unitSymbol hE s N g) • x - l ((s.rep g).conj (grading hE)) • x) := by
  have hdiff :
      read l (unitSymbol hE s N g) • x -
          l ((s.rep g).conj (grading hE)) • x =
        (MvPolynomial.X ((l.comp (s.rep g).conj.toLinearMap).comp (middleLift hE)) :
          Poly (middle Q E)) • x := by
    rw [unit_action (s := s) hE hx l g x]
    abel
  rw [laurent_coefficient_symbol hE s hx l g i x, hdiff]

end BMSZ.Theory.LeviExtension.Effective
