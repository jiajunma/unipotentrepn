import CombUnipotent.LeviExtension.RationalGraphLift
import CombUnipotent.LeviExtension.PencilSectionValue
import CombUnipotent.LeviExtension.PencilSectionOpen
import CombUnipotent.LeviExtension.PencilSectionIdentification

/-! # Lift a family of operators to one geometric character while preserving the specified value of time -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ Ω : Type} [AddCommGroup E] [Module ℂ E]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    {U B : Type} [AddCommGroup U] [Module ℂ U] [CommRing B] [Algebra ℂ B]
    [Finite σ] [FiniteDimensional ℂ U]
    (x : σ → Ω) (X : Ω ⊗[ℂ] U) (D : B ⊗[ℂ] U) (F : E → U) (a : B)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Lift a family of operators to one geometric character while preserving the specified value of time. -/
theorem pencil_section_lift [Algebra.FiniteType ℂ B] [IsAlgClosed Ω]
    (hx : local_point x) (t : σ) (ht : x t ≠ 0)
    (hv : ∀ l : Dual ℂ U, rational_value e x (fun y ↦ l (F y)) (read l X))
    (hl : near_zero e (fun y ↦ e y t ≠ 0 →
      ∃ z : B →ₐ[ℂ] ℂ, z a = e y t ∧ z.toLinearMap.rTensor U D = (1 : ℂ) ⊗ₜ[ℂ] F y)) :
    ∃ w : B →ₐ[ℂ] Ω, w a = x t ∧ w.toLinearMap.rTensor U D = X := by
  let v := Module.finBasis ℂ U
  obtain ⟨w, hw⟩ := rational_graph_lift e x
    (ι := Option (Fin (finrank ℂ U)))
    (b := fun i ↦ i.elim (x t) (fun j ↦ read (v.coord j) X))
    (F := fun i y ↦ i.elim (e y t) (fun j ↦ v.coord j (F y)))
    (c := fun i ↦ i.elim a (fun j ↦ read (v.coord j) D))
    hx t ht
    (pencil_section_value (e := e) (v := v) (x := x) (X := X) (t := t) (F := F) hv)
    (pencil_section_open (e := e) (v := v) (D := D) (a := a) (t := t) (F := F) hl)
  exact ⟨w, pencil_section_identification (v := v) (x := x) (X := X) (D := D) (a := a) (t := t) w hw⟩

end BMSZ.Theory.LeviExtension.Effective
