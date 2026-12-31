import CombUnipotent.LeviExtension.PuncturedEquationVariable
import CombUnipotent.LeviExtension.PuncturedEquationLinear
import CombUnipotent.LeviExtension.PuncturedEquationPoint
import CombUnipotent.LeviExtension.PuncturedEquationEffective
import CombUnipotent.LeviExtension.PuncturedPolynomialLift

/-! # The lift holds for the time variable and every functional variable -/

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

/-- The lift holds for the time variable and every functional variable. -/
theorem punctured_equation_lift {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Group G] {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q) (N : Type) [AddCommGroup N] [Module (Poly (middle Q E)) N] {ι : Type} [Fintype ι] [DecidableEq ι] (b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ)) (hx : Mixed.OnSlice hE.adapted.space N) (g₀ : G) : ∀ i : Option (Coordinate V), polynomialLift hE.adapted.space (extension (Poly (middle Q E)) N) (LaurentPolynomial.T 1) (symbolChartAt hE s N b hx g₀) (pencilChartAt hE s b g₀) (MvPolynomial.X i) := by
  intro i
  cases i with
  | none =>
      exact punctured_equation_variable hE s N b hx g₀
  | some r =>
      exact punctured_equation_linear hE s N b hx g₀ r

end BMSZ.Theory.LeviExtension.Effective
