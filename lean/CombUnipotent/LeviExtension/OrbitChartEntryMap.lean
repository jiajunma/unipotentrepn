import CombUnipotent.Orbit.Eigenflag.CartanDirections
import CombUnipotent.Orbit.Eigenflag.OrbitParameters
import CombUnipotent.Orbit.Eigenflag.EquivariantOrbitProjection

/-! # The bracket witness for each target is a preimage under q -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (C : ClassicalSpace V) (T : End ℂ V)

/-- The bracket witness for each target is a preimage under q. -/
theorem orbit_chart_entry_map (ht : T ∈ C.p)
    (q : C.k →ₗ[ℂ] ↥(orbit_directions C T ⊓ C.p))
    (he : ∀ D, (q D).val = ⁅D.val, T⁆) : Function.Surjective q := by
  intro A
  have hA : A.val ∈ orbit_directions C T ∧ A.val ∈ C.p :=
    Submodule.mem_inf.mp A.property
  obtain ⟨B, hB, hAB⟩ := (fixed_directions_iff (A := A.val) ht).mp hA
  refine ⟨⟨B, hB⟩, Subtype.ext ?_⟩
  calc
    (q (⟨B, hB⟩ : C.k)).val = ⁅B, T⁆ := he ⟨B, hB⟩
    _ = A.val := hAB.symm

end BMSZ.Theory.LeviExtension.Effective
