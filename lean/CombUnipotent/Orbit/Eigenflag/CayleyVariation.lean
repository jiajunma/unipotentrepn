import CombUnipotent.Orbit.Eigenflag.Cayley

/-! # Infinitesimal isometric motion with prescribed skew speed -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

variable {r : (V ⧸ P) →ₗ[ℂ] V} {Q : Submodule ℂ V} {w : P →ₗ[ℂ] V ⧸ P}

variable {D A H L : Module.End ℂ V} {E : Type*} [AddCommGroup E] [Module ℂ E]
  {σ : Type*} {e : E ≃ₗ[ℂ] (σ → ℂ)} {a : σ → TrivSqZeroExt ℂ ℂ}

theorem local_point.zero (σ : Type*) : local_point (0 : σ → TrivSqZeroExt ℂ ℂ) := by
  have h : local_point (0 : σ → ℂ) := fun _ hq ↦ isUnit_iff_ne_zero.mpr hq
  have k := h.map (Algebra.ofId ℂ (TrivSqZeroExt ℂ ℂ))
  simp only [Pi.zero_apply,map_zero] at k
  exact k

theorem cayley_variation {M : E → Module.End ℂ V} (h : variation e a M D)
    (h₀ : M 0 = 0) (hx : local_point a) (ha : ∀ i, (a i).fst = 0) :
    variation e a (fun y ↦ cayley (M y)) (D+D) := by
  have hc := variation.const e a (1 : Module.End ℂ V)
  have hi := inverse_variation (hc.sub h) (by rw [h₀,sub_zero]) hx ha
  have hu := (hc.add h).mul hi
  simp only [h₀,sub_zero,zero_sub,neg_neg,zero_add,add_zero,Ring.inverse_one,
    one_mul,mul_one] at hu
  exact hu

/-- Scaling by a half cancels the factor of two in the Cayley
differential. -/
def motion (d : E →ₗ[ℂ] Module.End ℂ V) (y : E) : Module.End ℂ V :=
  cayley ((2 : ℂ)⁻¹ • d y)

omit [FiniteDimensional ℂ V] in
theorem motion_zero (d : E →ₗ[ℂ] Module.End ℂ V) : motion d 0 = 1 := by
  rw [motion,map_zero,smul_zero,cayley_zero]

theorem motion_variation [Finite σ] (e : E ≃ₗ[ℂ] (σ → ℂ))
    (d : E →ₗ[ℂ] Module.End ℂ V) (hx : local_point a) (ha : ∀ i, (a i).fst = 0) :
    variation e a (motion d) (d (affine_direction e a)) := by
  have hu := cayley_variation (variation.linear e ha ((2:ℂ)⁻¹ • d)) (map_zero _) hx ha
  simp only [LinearMap.smul_apply,← add_smul] at hu
  rw [show (2:ℂ)⁻¹ + 2⁻¹ = 1 by norm_num,one_smul] at hu
  exact hu

end BMSZ.Orbit.Eigenflag
