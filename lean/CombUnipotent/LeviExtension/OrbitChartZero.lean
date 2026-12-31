import CombUnipotent.LeviExtension.OrbitChartFixed
import CombUnipotent.Orbit.Eigenflag.CartanDirections
import CombUnipotent.Orbit.Eigenflag.OrbitParameters
import CombUnipotent.Orbit.Eigenflag.EquivariantOrbitProjection

/-! # A fixed point of the Cartan action has zero minus-direction coordinates -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (C : ClassicalSpace V) (T : End ℂ V) (ht : T ∈ C.p)
    {α β : Type} (u : orbit_directions C T ≃ₗ[ℂ] (α ⊕ β → ℂ))

/-- A fixed point of the Cartan action has zero minus-direction coordinates. -/
theorem orbit_chart_zero
    (hn : ∀ (y : orbit_directions C T) (j : β), u (cartan_orbit ht y) (Sum.inr j) = -u y (Sum.inr j))
    (x : orbit_directions C T) (hx : x.val ∈ C.p) :
    ∀ (j : β), u x (Sum.inr j) = (0 : ℂ) := by
  have hmem : x.val ∈ orbit_directions C T ∧ x.val ∈ C.p := ⟨x.prop, hx⟩
  obtain ⟨A, hA, hEq⟩ := (fixed_directions_iff ht).mp hmem
  have hfix : cartan_orbit ht x = x :=
    (cartan_orbit_fixed_iff ht x).mpr ⟨A, hA, hEq⟩
  intro j
  have h := hn x j
  rw [hfix] at h
  have h2 : (2 : ℂ) * u x (Sum.inr j) = 0 := by
    rw [two_mul, add_eq_zero_iff_eq_neg]
    exact h
  rcases mul_eq_zero.mp h2 with h' | h'
  · norm_num at h'
  · exact h'

end BMSZ.Theory.LeviExtension.Effective
