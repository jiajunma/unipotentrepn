import CombUnipotent.LeviExtension.PuncturedEquationEntry
import CombUnipotent.LeviExtension.PuncturedEquationParameter
import CombUnipotent.LeviExtension.CompactMotionProduct
import CombUnipotent.LeviExtension.MatrixChartSurjective

/-! # The translated coordinate composites agree after composition with the middle lift -/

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

/-- The translated coordinate composites agree after composition with the middle lift. -/
theorem lattice_translate_linear : (l.comp (s.rep (g*z)).conj.toLinearMap).comp (middleLift hE) = ((l.comp (s.rep g).conj.toLinearMap).comp (s.rep z).conj.toLinearMap).comp (middleLift hE) := by
  apply LinearMap.ext
  intro u
  simp only [LinearMap.comp_apply]
  exact congrArg (fun x => l x) (compact_motion_product (s := s) g z (middleLift hE u)).symm

end BMSZ.Theory.LeviExtension.Effective
