import CombUnipotent.LeviExtension.PuncturedEquationParameter
import CombUnipotent.LeviExtension.PuncturedEquationCoordinates
import CombUnipotent.LeviExtension.PuncturedEquationPoint
import CombUnipotent.LeviExtension.PuncturedEquationEffective
import CombUnipotent.LeviExtension.PuncturedPolynomialLift

/-! # The variable lift is witnessed by Polynomial.X -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.Analysis.SectionTen.Moment
open BMSZ.AC LaurentPolynomial
open scoped Classical
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Group G]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {xs : DualPart} {Z T : End ℂ V} {a : ℂ} {y : End ℂ (middle Q E)} {g : G}
    (N : Type) [AddCommGroup N] [Module (Poly (middle Q E)) N]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (hx : Mixed.OnSlice hE.adapted.space N)
    (g₀ : G) (l : Coordinate V)

/-- The variable lift is witnessed by Polynomial.X. -/
theorem punctured_equation_variable :
  polynomialLift hE.adapted.space (extension (Poly (middle Q E)) N) (LaurentPolynomial.T 1) (symbolChartAt hE s N b hx g₀) (pencilChartAt hE s b g₀) (MvPolynomial.X none) := by
  refine ⟨Polynomial.X, ?_, ?_⟩
  · rw [Polynomial.eval₂_X]
    exact punctured_equation_parameter hE s N b hx g₀
  · intro u c
    rw [Polynomial.eval₂_X]
    exact (punctured_equation_coordinates hE s b g₀ (0 : Coordinate V) u c).1

end BMSZ.Theory.LeviExtension.Effective
