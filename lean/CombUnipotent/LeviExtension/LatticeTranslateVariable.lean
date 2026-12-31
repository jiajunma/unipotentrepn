import CombUnipotent.LeviExtension.LatticeTranslateEntry
import CombUnipotent.LeviExtension.PuncturedEquationEntry
import CombUnipotent.LeviExtension.PuncturedEquationParameter
import CombUnipotent.LeviExtension.CompactMotionProduct
import CombUnipotent.LeviExtension.MatrixChartSurjective

/-! # The generator formula is compatible with translation from z to g*z -/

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
    (N : Type) [AddCommGroup N] [Module (Poly (middle Q E)) N]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (hx : Mixed.OnSlice hE.adapted.space N)
    (g z : G) (l : Coordinate V)

/-- The generator formula is compatible with translation from z to g*z. -/
theorem lattice_translate_variable :
    ∀ i : Option (Coordinate V), symbolChartAt hE s N b hx (g*z) (MvPolynomial.X i) = symbolChartAt hE s N b hx z (MvPolynomial.X ((Option.map fun l : Coordinate V ↦ l.comp (s.rep g).conj.toLinearMap) i)) := by
  intro i
  cases i with
  | none =>
      change symbolChartAt hE s N b hx (g*z) (MvPolynomial.X none) =
        symbolChartAt hE s N b hx z (MvPolynomial.X none)
      exact (punctured_equation_parameter hE s N b hx (g*z)).trans
        (punctured_equation_parameter hE s N b hx z).symm
  | some ℓ =>
      change symbolChartAt hE s N b hx (g*z) (MvPolynomial.X (some ℓ)) =
        symbolChartAt hE s N b hx z
          (MvPolynomial.X (some (ℓ.comp (s.rep g).conj.toLinearMap)))
      rw [punctured_equation_entry hE s N b hx (g*z) ℓ,
        punctured_equation_entry hE s N b hx z (ℓ.comp (s.rep g).conj.toLinearMap)]
      have hscalar :
          (ℓ.comp (s.rep g).conj.toLinearMap) ((s.rep z).conj (grading hE)) =
            ℓ ((s.rep (g*z)).conj (grading hE)) := by
        change ℓ ((s.rep g).conj ((s.rep z).conj (grading hE))) =
          ℓ ((s.rep (g*z)).conj (grading hE))
        exact congrArg ℓ (compact_motion_product (s := s) g z (grading hE))
      have hlin :
          (ℓ.comp (s.rep (g*z)).conj.toLinearMap).comp (middleLift hE) =
            ((ℓ.comp (s.rep g).conj.toLinearMap).comp
              (s.rep z).conj.toLinearMap).comp (middleLift hE) := by
        apply LinearMap.ext
        intro X₀
        change ℓ ((s.rep (g*z)).conj ((middleLift hE) X₀)) =
          ℓ ((s.rep g).conj ((s.rep z).conj ((middleLift hE) X₀)))
        exact congrArg ℓ
          (compact_motion_product (s := s) g z ((middleLift hE) X₀)).symm
      rw [← hscalar, hlin]

end BMSZ.Theory.LeviExtension.Effective
