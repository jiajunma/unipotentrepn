import CombUnipotent.LeviExtension.LaurentCartanImage
import CombUnipotent.LeviExtension.MatrixChartEntryMap
import CombUnipotent.LeviExtension.MatrixChartParameter
import CombUnipotent.LeviExtension.WittPunctured
import CombUnipotent.LeviExtension.WittCartanZero
import CombUnipotent.LeviExtension.MatrixChartSurjective

/-! # Read the effective polynomial symbol at a compact point -/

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

/-- Read the effective polynomial symbol at a compact point -/
def symbolChartAt : MvPolynomial (Option (Coordinate V)) ℂ →ₐ[ℂ] punctured (Poly (middle Q E)) N :=
  ((Pi.evalAlgHom ℂ (fun _ : G ↦ punctured (Poly (middle Q E)) N) g₀).comp
    (laurentRing hE s N).val).comp
      ((laurentCartanAction hE s N Q.g b hx (fun _ h ↦ h.1)).comp
        (matrixChartPresentation Q.g b))

end BMSZ.Theory.LeviExtension.Effective
