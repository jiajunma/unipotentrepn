import CombUnipotent.LeviExtension.PuncturedEquationEffective
import CombUnipotent.LeviExtension.PuncturedEquationPoint

/-! # The chart entry reduces to the effective-symbol entry -/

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

/-- The chart entry reduces to the effective-symbol entry. -/
theorem punctured_equation_entry :
    (symbolChartAt hE s N b hx g₀) (MvPolynomial.X (some l)) =
      LaurentPolynomial.T 1 *
          algebraMap ℂ (punctured (Poly (middle Q E)) N)
            (l ((s.rep g₀).conj (grading hE))) +
        extension (Poly (middle Q E)) N
          (MvPolynomial.X ((l.comp (s.rep g₀).conj.toLinearMap).comp (middleLift hE))) := by
  unfold symbolChartAt
  simp only [AlgHom.comp_apply]
  rw [laurent_cartan_image hE s N Q.g b hx (fun _ h ↦ h.1)
    (MvPolynomial.X (some l))]
  rw [MvPolynomial.aeval_X]
  exact witt_entry hE s (extension (Poly (middle Q E)) N)
    (witt_cartan_zero hE N hx) (LaurentPolynomial.T 1) l g₀

end BMSZ.Theory.LeviExtension.Effective
