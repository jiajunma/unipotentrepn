import CombUnipotent.LeviExtension.PencilEntryImage
import CombUnipotent.LeviExtension.PencilEntryPolynomial
import CombUnipotent.LeviExtension.WittMiddleConjugate
import CombUnipotent.LeviExtension.WittMiddle
import CombUnipotent.Orbit.Eigenflag.MovingIncidence
import CombUnipotent.Orbit.Eigenflag.ImageEquations
import CombUnipotent.LeviExtension.MatrixChartSurjective
import CombUnipotent.LeviExtension.MatrixChartParameterMap
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.LeviExtension.GeometricRead
import CombUnipotent.LeviExtension.MatrixChartEntry

/-! # The pencil evaluation vanishes by identifying it with a chart evaluation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.Orbit.Eigenflag
open ClassicalSpace ClassicalSpace.PolarOrbit Levi

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {xs : DualPart} {G : Type} [Group G] (s : Cover G Q) {H : Subgroup G}
    {y : Module.End ℂ (middle Q E)}
    (r : H → (middle Q E ≃ₗ[ℂ] middle Q E))
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (T : Module.End ℂ V)
open Effective

/-- The pencil evaluation vanishes by identifying it with a chart evaluation. -/
theorem pencil_entry_vanishing
    (ht : T ∈ Q.p)
    (F : MvPolynomial ι ℂ)
    (hF : ∀ z ∈ incidence_image Q T xs (finrank ℂ E), T + z.1.val ∈ Q.p → MvPolynomial.aeval (b z) F = 0)
    (p : MvPolynomial (Option (Dual ℂ (Module.End ℂ V))) ℂ)
    (hp : (matrixChartPresentation Q.g b) p = F)
    (Z : Module.End ℂ V)
    (a : ℂ)
    (D : Submodule ℂ V)
    (hZ : Z ∈ Q.p)
    (hi : incidence Q xs (finrank ℂ E) Z a D) :
    MvPolynomial.aeval (fun i : Option (Dual ℂ (Module.End ℂ V)) ↦ (i.getD (0 : Dual ℂ (Module.End ℂ V))) Z + (-((i.getD (0 : Dual ℂ (Module.End ℂ V))) T) + a * matrixChartEntry Q.g i (0,1))) p = 0 := by
  obtain ⟨z, hz, hmat, htime⟩ := pencil_entry_image (T := T) ht Z a D hZ hi
  have hQp : T + z.1.val ∈ Q.p := by
    rw [hmat]
    exact hZ
  have hFz : MvPolynomial.aeval (b z) F = 0 := hF z hz hQp
  have hzero : MvPolynomial.aeval (b z) ((matrixChartPresentation Q.g b) p) = 0 := by
    rw [hp]
    exact hFz
  rw [pencil_entry_polynomial Q.g b T z p, hmat, htime] at hzero
  exact hzero

end BMSZ.Theory.LeviExtension.CompactBase
