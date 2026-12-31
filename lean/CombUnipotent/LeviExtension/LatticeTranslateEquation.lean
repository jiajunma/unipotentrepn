import CombUnipotent.LeviExtension.LatticeTranslateVariable
import CombUnipotent.LeviExtension.PuncturedEquationEntry
import CombUnipotent.LeviExtension.PuncturedEquationParameter
import CombUnipotent.LeviExtension.CompactMotionProduct
import CombUnipotent.LeviExtension.MatrixChartSurjective

/-! # The translation equation follows by comparing algebra-homomorphism values on polynomial generators -/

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

/-- The translation equation follows by comparing algebra-homomorphism values on polynomial generators. -/
theorem lattice_translate_equation :
    symbolChartAt hE s N b hx (g*z) = (symbolChartAt hE s N b hx z).comp (MvPolynomial.rename (Option.map fun l : Coordinate V ↦ l.comp (s.rep g).conj.toLinearMap)) := by
  apply MvPolynomial.algHom_ext
  intro i
  simpa only [AlgHom.comp_apply, MvPolynomial.rename_X] using
    (lattice_translate_variable (hE := hE) (s := s) (N := N) (b := b)
      (hx := hx) (g := g) (z := z)) i

end BMSZ.Theory.LeviExtension.Effective
