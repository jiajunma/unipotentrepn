import CombUnipotent.LeviExtension.LatticeTranslateLinear
import CombUnipotent.LeviExtension.PuncturedEquationEntry
import CombUnipotent.LeviExtension.PuncturedEquationParameter
import CombUnipotent.LeviExtension.CompactMotionProduct
import CombUnipotent.LeviExtension.MatrixChartSurjective

/-! # The symbol chart entry satisfies the stated translation formula -/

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

/-- The symbol chart entry satisfies the stated translation formula. -/
theorem lattice_translate_entry :
    symbolChartAt hE s N b hx (g*z) (MvPolynomial.X (some l)) =
      symbolChartAt hE s N b hx z
        (MvPolynomial.X (some (l.comp (s.rep g).conj.toLinearMap))) := by
  have h₁ :
      (l.comp (s.rep g).conj.toLinearMap) ((s.rep z).conj (grading hE)) =
        l ((s.rep (g*z)).conj (grading hE)) := by
    rw [LinearMap.comp_apply]
    exact congrArg (fun y => l y)
      (compact_motion_product (s := s) g z (grading hE))
  have h₂ :
      (l.comp (s.rep (g*z)).conj.toLinearMap).comp (middleLift hE) =
        ((l.comp (s.rep g).conj.toLinearMap).comp (s.rep z).conj.toLinearMap).comp
          (middleLift hE) := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply]
    exact (congrArg (fun y => l y)
      (compact_motion_product (s := s) g z (middleLift hE x))).symm
  rw [punctured_equation_entry hE s N b hx (g*z) l,
    punctured_equation_entry hE s N b hx z
      (l.comp (s.rep g).conj.toLinearMap)]
  rw [h₁, h₂]

end BMSZ.Theory.LeviExtension.Effective
