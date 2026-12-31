import CombUnipotent.LeviExtension.RationalGraphLift
import CombUnipotent.LeviExtension.MatrixParameterIdentification
import CombUnipotent.LeviExtension.MatrixParameterValue
import CombUnipotent.LeviExtension.MatrixParameterOpen

/-! # Lift a rational family of operators to a geometric character using its complex realizations at nonzero time -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ Ω : Type} [AddCommGroup E] [Module ℂ E]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    {U B : Type} [AddCommGroup U] [Module ℂ U] [CommRing B] [Algebra ℂ B]
    [Finite σ] [FiniteDimensional ℂ U]
    (x : σ → Ω) (X : Ω ⊗[ℂ] U) (D : B ⊗[ℂ] U) (F : E → U)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Lift a rational family of operators to a geometric character using its complex realizations at nonzero time. -/
theorem matrix_parameter_lift [Algebra.FiniteType ℂ B] [IsAlgClosed Ω]
    (hx : local_point x) (t : σ) (ht : x t ≠ 0)
    (hv : ∀ l : Dual ℂ U, rational_value e x (fun y ↦ l (F y)) (read l X))
    (hl : near_zero e (fun y ↦ e y t ≠ 0 →
      ∃ z : B →ₐ[ℂ] ℂ, z.toLinearMap.rTensor U D = (1 : ℂ) ⊗ₜ[ℂ] F y)) :
    ∃ w : B →ₐ[ℂ] Ω, w.toLinearMap.rTensor U D = X := by
  classical
  let v := Module.finBasis ℂ U
  have hv' := matrix_parameter_value (e := e) (v := v) (x := x) (X := X) (F := F) hv
  have hl' := matrix_parameter_open (e := e) (v := v) (D := D) (F := F) t hl
  obtain ⟨w, hw⟩ := rational_graph_lift
    (ι := Fin (finrank ℂ U)) (e := e) (x := x)
    (b := fun i ↦ read (v.coord i) X)
    (F := fun i y ↦ v.coord i (F y))
    (c := fun i ↦ read (v.coord i) D)
    hx t ht hv' hl'
  exact ⟨w, matrix_parameter_identification (v := v) (X := X) (D := D) w hw⟩

end BMSZ.Theory.LeviExtension.Effective
