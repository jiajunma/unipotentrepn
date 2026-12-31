import CombUnipotent.LeviExtension.PuncturedEquationEffective
import CombUnipotent.LeviExtension.PuncturedEquationPoint

/-! # The none chart variable maps to T 1 -/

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

/-- The none chart variable maps to T 1. -/
theorem punctured_equation_parameter :
    (symbolChartAt hE s N b hx g₀) (MvPolynomial.X none) = LaurentPolynomial.T 1 := by
  change ((laurentCartanAction hE s N Q.g b hx (fun _ h ↦ h.1)
    (matrixChartPresentation Q.g b (MvPolynomial.X none))).val g₀) = _
  rw [laurent_cartan_image hE s N Q.g b hx (fun _ h ↦ h.1)
    (MvPolynomial.X none), MvPolynomial.aeval_X]
  rfl

end BMSZ.Theory.LeviExtension.Effective
