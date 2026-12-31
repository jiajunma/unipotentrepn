import CombUnipotent.LeviExtension.LaurentCartanImage
import CombUnipotent.LeviExtension.MatrixChartEntryMap
import CombUnipotent.LeviExtension.MatrixChartParameter
import CombUnipotent.LeviExtension.WittPunctured
import CombUnipotent.LeviExtension.WittCartanZero
import CombUnipotent.LeviExtension.MatrixChartSurjective

/-! # Evaluate the geometric pencil in the same finite chart -/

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

/-- Evaluate the geometric pencil in the same finite chart -/
def pencilChartAt (u : ↥hE.adapted.space.p) (c : ℂ) :
    MvPolynomial (Option (Coordinate V)) ℂ →ₐ[ℂ] ℂ :=
  (MvPolynomial.aeval (b (⟨total hE s g₀ c u.val,
    (total_cartan hE s g₀ c u.prop).1⟩, c))).comp (matrixChartPresentation Q.g b)

end BMSZ.Theory.LeviExtension.Effective
