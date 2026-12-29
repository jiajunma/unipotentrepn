import CombUnipotent.Orbit.Eigenflag.FlagCone

/-! # Closedness of the isotropic eigenflag incidence cone -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


open MvPolynomial

variable {τ σ : Type}
  {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)} {d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)}

/-- Closedness of the actual incidence cone in affine coordinates,
proved by specialization on any nonzero bracket. -/
theorem flag_cone_closed [Finite τ] [Finite σ] (ht : T ∈ C.g) :
    cone_closed (flag_cone T xs b d) := by
  intro x z hz
  have hs := shifted_meets hz
  let e := LinearEquiv.refl ℂ (τ ⊕ σ → ℂ)
  let Y := fun t : τ ⊕ σ → ℂ ↦ b.symm (left_shift x t)
  let F := fun t : τ ⊕ σ → ℂ ↦ d.symm (right_shift z t)
  have hy : regular_vector e Y := (regular_left_shift x).map b.symm.toLinearMap
  have hf : regular_vector e F := (regular_right_shift z).map d.symm.toLinearMap
  have hi (t) (hm : t ∈ shifted_cone x z (flag_cone T xs b d)) :
      flag_tensor C xs k (T + (Y t).1.val) (Y t).2 (F t) := by
    obtain ⟨y,w,hw,rfl⟩ := hm
    unfold Y F
    rw [left_shift_difference,right_shift_difference]
    exact hw
  have hc := flag_tensor_specialization (Y := fun t ↦ (Y t).1) (a := fun t ↦ (Y t).2)
    ht hf (hy.map (LinearMap.fst ℂ _ _)) (hy.map (LinearMap.snd ℂ _ _)) hs hi
  unfold Y F at hc
  rw [left_shift_zero,right_shift_zero] at hc
  exact hc

end BMSZ.Orbit.Eigenflag
