import CombUnipotent.LeviExtension.LaurentDegreeRepresentation
import CombUnipotent.LeviExtension.EffectivePunctured
import CombUnipotent.LeviExtension.AmbientLaurentAction
import CombUnipotent.LeviExtension.StableFunctionModule
import CombUnipotent.LeviExtension.LaurentCartanParameter
import CombUnipotent.LeviExtension.LaurentCartanImage
import CombUnipotent.LeviExtension.TotalCoordinateFraction
import CombUnipotent.LeviExtension.MatrixChartParameterMap
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-! # Specialize the presentation and evaluation identities at the none parameter -/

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

/-- Specialize the presentation and evaluation identities at the none parameter. -/
theorem covariant_lattice_parameter :
    (laurentCartanAction hE s N Q.g b hx (fun _ h ↦ h.1))
        (matrixChartPolynomial b (matrixChartEntry Q.g none)) =
      MvPolynomial.aeval
        (totalCoefficient (laurentSymbol hE s N) (LaurentPolynomial.T 1)
          (LaurentPolynomial.T (-1)))
        (MvPolynomial.X (none : Option (Module.Dual ℂ (End ℂ V))) :
          MvPolynomial (Option (Module.Dual ℂ (End ℂ V))) ℂ) := by
  rw [← matrix_chart_parameter_map Q.g b (none : Option (Module.Dual ℂ (End ℂ V)))]
  exact laurent_cartan_image hE s N Q.g b hx (fun _ h ↦ h.1)
    (MvPolynomial.X (none : Option (Module.Dual ℂ (End ℂ V))))

end BMSZ.Theory.LeviExtension.Effective
