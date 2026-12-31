import CombUnipotent.Orbit.Eigenflag.CartanDirections
import CombUnipotent.Orbit.Eigenflag.OrbitParameters
import CombUnipotent.Orbit.Eigenflag.EquivariantOrbitProjection

/-! # The commutator lies in both defining submodules -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (C : ClassicalSpace V) (T : End ℂ V)

/-- The commutator lies in both defining submodules. -/
theorem orbit_chart_positive (ht : T ∈ C.p) :
    ∀ D : C.k, ⁅D.val, T⁆ ∈ (orbit_directions C T ⊓ C.p : Submodule ℂ (End ℂ V)) := by
  intro D
  exact Submodule.mem_inf.mpr ((fixed_directions_iff ht).mpr ⟨D.val, D.prop, rfl⟩)

end BMSZ.Theory.LeviExtension.Effective
