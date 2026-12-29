import CombUnipotent.Symmetric.MarkedRelabel
import CombUnipotent.Symmetric.MarkedCrossWeight
import CombUnipotent.Symmetric.MarkedRays

/-! # Transport of lattice characters and exponential curves between matched tori -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Matches
open Det

variable {n : ℕ} {x y : Marked n} {σ : S n} (hp : x.Matches y σ) {u : Bool}

def moveVelocity (v : x.motions u) : y.motions u :=
  ⟨v.val ∘ σ.symm, fun i ↦ by
    simp only [Function.comp_apply, ← hp.symm i]
    exact v.property _⟩

def velocity (u : Bool) : x.motions u ≃ₗ[ℝ] y.motions u where
  toFun := hp.moveVelocity
  invFun := hp.symm.moveVelocity
  left_inv v := Subtype.ext (funext fun i ↦ congrArg v.val (σ.symm_apply_apply i))
  right_inv v := Subtype.ext (funext fun i ↦ congrArg v.val (σ.apply_symm_apply i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem velocity_apply (v : x.motions u) (i : Fin n) :
    (hp.velocity u v).val i = v.val (σ.symm i) := rfl

theorem relabel_ray (v : x.motions u) :
    hp.relabel u (ray v) = ray (hp.velocity u v) := rfl

theorem derivative_velocity (w : Fin n → ℤ) (v : x.motions u) :
    derivative w (hp.velocity u v) = derivative (arrange σ w) v := by
  rw [derivative, ← Equiv.sum_comp σ, derivative]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [velocity_apply, σ.symm_apply_apply]; rfl

theorem relabel_lattice (w : Fin n → ℤ) (z : x.torus u) :
    y.latticeChar u w (hp.relabel u z) = x.latticeChar u (arrange σ w) z := by
  change ∏ i, values (hp.relabel u z) i ^ w i = ∏ i, values z i ^ w (σ i)
  rw [← Equiv.prod_comp σ]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [relabel_apply, σ.symm_apply_apply]

theorem relabel_up (v : x.motions true) :
    hp.relabelCover (up v) = up (hp.velocity true v) := by
  apply Det.ext
  · rw [relabel_project, project_up, project_up, relabel_ray]
  · rw [relabel_phase, phase_up, phase_up, derivative_velocity]
    rfl

theorem relabel_weight (χ : y.torus u →* ℂ) (w : Fin n → ℤ) :
    HasWeight (χ.comp (hp.relabel u).toMonoidHom) (arrange σ w) ↔ HasWeight χ w := by
  rw [weight_iff, weight_iff, (hp.velocity u).surjective.forall]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, relabel_ray, derivative_velocity]

theorem relabel_liftWeight (χ : y.detCover →* ℂ) (w : Fin n → ℤ) :
    HasLiftWeight (χ.comp hp.relabelCover.toMonoidHom) (arrange σ w) ↔ HasLiftWeight χ w := by
  rw [lift_weight_iff, lift_weight_iff, (hp.velocity true).surjective.forall]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, relabel_up, derivative_velocity]

end BMSZ.Counting.Symmetric.Marked.Matches
