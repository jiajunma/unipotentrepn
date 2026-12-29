import CombUnipotent.Orbit.Eigenflag.MovingMatrix
import CombUnipotent.Orbit.Eigenflag.ProductVariation

/-! # The first variation after any projection onto the orbit directions -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

variable {r : (V ⧸ P) →ₗ[ℂ] V} {Q : Submodule ℂ V} {w : P →ₗ[ℂ] V ⧸ P}

variable {H : Module.End ℂ V} {d : Parameters C T →ₗ[ℂ] Module.End ℂ V}
  {σ : Type*} {e : Parameters C T ≃ₗ[ℂ] (σ → ℂ)} {a : σ → TrivSqZeroExt ℂ ℂ}

def projected_family (H : Module.End ℂ V) (d : Parameters C T →ₗ[ℂ] Module.End ℂ V)
    (p : Module.End ℂ V →ₗ[ℂ] orbit_directions C T) (y : Parameters C T) : Parameters C T :=
  (p (moving_matrix T H d y - T),y.2)

/-- The projected pencil has the required first variation
even when the chosen parameter direction projects nontrivially. -/
theorem projected_family_variation [Finite σ] (e : Parameters C T ≃ₗ[ℂ] (σ → ℂ))
    (H : Module.End ℂ V) (hd : lifts_directions C T d)
    {p : Module.End ℂ V →ₗ[ℂ] orbit_directions C T} (hp : orbit_projection C T p) :
    first_variation e (projected_family H d p) (parameter_shear p H) := by
  apply first_variation.of_vector
  · rw [projected_family,moving_matrix_zero,sub_self,map_zero,Prod.snd_zero]
    rfl
  intro a hx ha
  have hm := moving_matrix_variation e H hd hx ha
  have hk := ((hm.sub (variation.const e a T)).map p).prod
    (variation.linear e ha (LinearMap.snd ℂ (orbit_directions C T) ℂ))
  rw [sub_zero,map_add,hp _,map_smul] at hk
  exact hk

end BMSZ.Orbit.Eigenflag
