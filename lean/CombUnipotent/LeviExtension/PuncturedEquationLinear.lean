import CombUnipotent.LeviExtension.PuncturedEquationEntry
import CombUnipotent.LeviExtension.PuncturedEquationCoordinates
import CombUnipotent.LeviExtension.PuncturedEquationPoint
import CombUnipotent.LeviExtension.PuncturedEquationEffective
import CombUnipotent.LeviExtension.PuncturedPolynomialLift

/-! # A linear polynomial witnesses the lifted equation -/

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

/-- A linear polynomial witnesses the lifted equation. -/
theorem punctured_equation_linear :
    polynomialLift hE.adapted.space (extension (Poly (middle Q E)) N) (LaurentPolynomial.T 1) (symbolChartAt hE s N b hx g₀) (pencilChartAt hE s b g₀) (MvPolynomial.X (some l)) := by
  unfold polynomialLift
  refine ⟨Polynomial.X *
      Polynomial.C (algebraMap ℂ (Poly (middle Q E))
        (l ((s.rep g₀).conj (grading hE)))) +
      Polynomial.C (MvPolynomial.X
        ((l.comp (s.rep g₀).conj.toLinearMap).comp (middleLift hE))), ?_, ?_⟩
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      Polynomial.eval₂_C]
    have hcomm : (extension (Poly (middle Q E)) N).toRingHom
        (algebraMap ℂ (Poly (middle Q E))
          (l ((s.rep g₀).conj (grading hE)))) =
        algebraMap ℂ (punctured (Poly (middle Q E)) N)
          (l ((s.rep g₀).conj (grading hE))) :=
      (extension (Poly (middle Q E)) N).commutes _
    rw [hcomm]
    exact punctured_equation_entry hE s N b hx g₀ l
  · intro u c
    rw [(punctured_equation_coordinates hE s b g₀ l u c).2]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      Polynomial.eval₂_C]
    simp only [ev, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C,
      MvPolynomial.eval_X]

end BMSZ.Theory.LeviExtension.Effective
