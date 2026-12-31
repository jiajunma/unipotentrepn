import CombUnipotent.LeviExtension.WittMiddleConjugate
import CombUnipotent.LeviExtension.WittMiddle
import CombUnipotent.Orbit.Eigenflag.MovingIncidence
import CombUnipotent.Orbit.Eigenflag.ImageEquations
import CombUnipotent.LeviExtension.MatrixChartSurjective
import CombUnipotent.LeviExtension.MatrixChartParameterMap
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.LeviExtension.GeometricRead
import CombUnipotent.LeviExtension.MatrixChartEntry

/-! # The difference class witnesses the incidence point -/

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

/-- The difference class witnesses the incidence point. -/
theorem pencil_entry_image (ht : T ∈ Q.p) (Z : Module.End ℂ V) (a : ℂ)
    (D : Submodule ℂ V) (hZ : Z ∈ Q.p)
    (hi : incidence Q xs (finrank ℂ E) Z a D) :
    ∃ z ∈ incidence_image Q T xs (finrank ℂ E), T + z.1.val = Z ∧ z.2 = a := by
  have hadd : T + (Z - T) = Z := by abel
  refine ⟨(⟨Z - T, Q.g.sub_mem hZ.1 ht.1⟩, a), ?_, ?_, ?_⟩
  · change ∃ P, incidence Q xs (finrank ℂ E) (T + (Z - T)) a P
    refine ⟨D, ?_⟩
    rw [hadd]
    exact hi
  · exact hadd
  · rfl

end BMSZ.Theory.LeviExtension.CompactBase
