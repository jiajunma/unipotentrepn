import CombUnipotent.LeviExtension.OrbitChartIdentification
import CombUnipotent.LeviExtension.OrbitChartCoordinates
import CombUnipotent.LeviExtension.OrbitChartRepresentation
import CombUnipotent.LeviExtension.OrbitChartPoint
import CombUnipotent.LeviExtension.OrbitChartTimeValue
import CombUnipotent.LeviExtension.OrbitChartModel

/-! # Extract the signed time chart and exactly the positive orbit polynomials of the common section -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (C : ClassicalSpace V) (T : End ℂ V)
    {α β : Type} (u : orbit_directions C T ≃ₗ[ℂ] (α ⊕ β → ℂ))
    (q : C.g →ₗ[ℂ] orbit_directions C T)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Extract the signed time chart and exactly the positive orbit polynomials of the common section. -/
theorem orbit_chart_section
    (ht : T ∈ C.p)
    (hq : ∀ x : orbit_directions C T, q ⟨x,directions_le ht.1 x.prop⟩ = x)
    (hpos : ∀ x i, u (cartan_orbit ht x) (Sum.inl i) = u x (Sum.inl i))
    (hneg : ∀ x j, u (cartan_orbit ht x) (Sum.inr j) = -u x (Sum.inr j))
    {ι : Type} (b : (C.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (W : Option (α ⊕ β) → MvPolynomial ι ℂ)
    (hW : linear_model b (parameter_coordinates u) (orbit_base_projection q) W) :
    ∃ (w : ↥(orbit_directions C T ⊓ C.p) ≃ₗ[ℂ] (α → ℂ))
      (e : (↥(orbit_directions C T ⊓ C.p) × ℂ) ≃ₗ[ℂ] (Option α → ℂ))
      (p : C.g × ℂ →ₗ[ℂ] ↥(orbit_directions C T ⊓ C.p)),
      (∀ y : ↥(orbit_directions C T ⊓ C.p) × ℂ, ∀ i : Option α, e y i = i.elim y.2 (w y.1)) ∧
      (∀ x : ↥(orbit_directions C T ⊓ C.p), p (⟨x.val,x.prop.2.1⟩,0) = x) ∧
      (∀ z : ℂ, p (0,z) = 0) ∧
      linear_model b w p (fun i ↦ W (some (Sum.inl i))) := by
  obtain ⟨w, hw⟩ := orbit_chart_identification C T ht u hpos hneg
  obtain ⟨e, he⟩ := orbit_chart_coordinates w
  obtain ⟨p, hp⟩ := orbit_chart_representation C T u q w
  refine ⟨w, e, p, he, ?_, ?_, ?_⟩
  · exact orbit_chart_point C T u q w p ht hq hw hp
  · exact orbit_chart_time_value C T u q w p hp
  · exact orbit_chart_model C T u q w p hp b W hW

end BMSZ.Theory.LeviExtension.Effective
