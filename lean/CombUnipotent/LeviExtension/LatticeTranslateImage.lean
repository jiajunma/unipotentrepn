import CombUnipotent.LeviExtension.LatticeTranslateEquation
import CombUnipotent.LeviExtension.PuncturedEquationEntry
import CombUnipotent.LeviExtension.PuncturedEquationParameter
import CombUnipotent.LeviExtension.CompactMotionProduct
import CombUnipotent.LeviExtension.MatrixChartSurjective

/-! # The translated symbol chart is the renamed symbol chart -/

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

/-- The translated symbol chart is the renamed symbol chart. -/
theorem lattice_translate_image (p : MvPolynomial (Option (Coordinate V)) ℂ) :
    ((laurentCartanAction hE s N Q.g b hx (fun _ h ↦ h.1)) (matrixChartPresentation Q.g b p)).val (g*z) = ((laurentCartanAction hE s N Q.g b hx (fun _ h ↦ h.1)) (matrixChartPresentation Q.g b (MvPolynomial.rename (Option.map fun l : Coordinate V ↦ l.comp (s.rep g).conj.toLinearMap) p))).val z := by
  let τ : Option (Coordinate V) → Option (Coordinate V) :=
    Option.map fun l : Coordinate V ↦ l.comp (s.rep g).conj.toLinearMap
  have H : symbolChartAt hE s N b hx (g*z) =
      (symbolChartAt hE s N b hx z).comp (MvPolynomial.rename τ) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.rename_X]
    cases i with
    | none =>
      change symbolChartAt hE s N b hx (g*z) (MvPolynomial.X none) =
        symbolChartAt hE s N b hx z (MvPolynomial.X none)
      rw [punctured_equation_parameter hE s N b hx (g*z),
        punctured_equation_parameter hE s N b hx z]
    | some u =>
      change symbolChartAt hE s N b hx (g*z) (MvPolynomial.X (some u)) =
        symbolChartAt hE s N b hx z
          (MvPolynomial.X (some (u.comp (s.rep g).conj.toLinearMap)))
      have hq :
          (u.comp (s.rep g).conj.toLinearMap) ((s.rep z).conj (grading hE)) =
            u ((s.rep (g*z)).conj (grading hE)) := by
        simpa using congrArg (fun t => u t)
          (compact_motion_product (s := s) g z (grading hE))
      have hL :
          ((u.comp (s.rep g).conj.toLinearMap).comp
              (s.rep z).conj.toLinearMap).comp (middleLift hE) =
            (u.comp (s.rep (g*z)).conj.toLinearMap).comp (middleLift hE) := by
        apply LinearMap.ext
        intro x
        simpa using congrArg (fun t => u t)
          (compact_motion_product (s := s) g z (middleLift hE x))
      rw [punctured_equation_entry hE s N b hx (g*z) u,
        punctured_equation_entry hE s N b hx z
          (u.comp (s.rep g).conj.toLinearMap), hq, hL]
  change symbolChartAt hE s N b hx (g*z) p =
    symbolChartAt hE s N b hx z
      (MvPolynomial.rename
        (Option.map fun l : Coordinate V ↦ l.comp (s.rep g).conj.toLinearMap) p)
  have Hp := congrArg (fun f => f p) H
  simpa [τ] using Hp

end BMSZ.Theory.LeviExtension.Effective
