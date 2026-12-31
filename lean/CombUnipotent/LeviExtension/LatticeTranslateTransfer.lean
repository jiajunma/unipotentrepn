import CombUnipotent.LeviExtension.LatticeTranslateImage
import CombUnipotent.LeviExtension.PuncturedEquationEntry
import CombUnipotent.LeviExtension.PuncturedEquationParameter
import CombUnipotent.LeviExtension.CompactMotionProduct
import CombUnipotent.LeviExtension.MatrixChartSurjective

/-! # Translated Laurent symbols are obtained by renaming matrix coordinates -/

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

/-- Translated Laurent symbols are obtained by renaming matrix coordinates. -/
theorem lattice_translate_transfer : ∀ f : MvPolynomial ι ℂ, ∃ f' : MvPolynomial ι ℂ, ∀ z : G, ((laurentCartanAction hE s N Q.g b hx (fun _ h ↦ h.1)) f).val (g*z) = ((laurentCartanAction hE s N Q.g b hx (fun _ h ↦ h.1)) f').val z := by
  classical
  intro f
  obtain ⟨p0, hp0⟩ := matrix_chart_surjective Q.g b f
  refine ⟨matrixChartPresentation Q.g b
    (MvPolynomial.rename (Option.map (fun l : Coordinate V ↦
      l.comp (s.rep g).conj.toLinearMap)) p0), ?_⟩
  intro z
  rw [← hp0]
  exact lattice_translate_image (hE := hE) (s := s) (N := N) (b := b) (hx := hx)
    (g := g) (z := z) p0

end BMSZ.Theory.LeviExtension.Effective
