import CombUnipotent.Orbit.Eigenflag.CoversFlags
import CombUnipotent.Orbit.Eigenflag.FiniteSlice

/-! # The normalized Plücker chart and its projection -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


open MvPolynomial

variable {τ σ : Type}
  {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)} {d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)}
  {L : Fin k → Dual ℂ V} {x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ} {z : σ → ℂ}

/-- The normalized chart with its full vanishing ideal. -/
abbrev flag_slice [Finite σ] (T : Module.End ℂ V) (xs : DualPart)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (d : Brackets V k ≃ₗ[ℂ] (σ → ℂ))
    (L : Fin k → Dual ℂ V) :=
  affine_slice (flag_cone T xs b d) (bracket_form τ d L)

abbrev flag_ring [Finite σ] (T : Module.End ℂ V) (xs : DualPart)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (d : Brackets V k ≃ₗ[ℂ] (σ → ℂ))
    (L : Fin k → Dual ℂ V) :=
  MvPolynomial σ (MvPolynomial τ ℂ) ⧸ cone_equations (flag_slice T xs b d L)

omit [FiniteDimensional ℂ V] in
theorem flag_slice_iff [Finite σ] :
    (x,z) ∈ flag_slice T xs b d L ↔
      flag_tensor C xs k (T + (base_pair b x).1.val) (base_pair b x).2 (d.symm z) ∧
        d.symm z L = 1 := by
  change (_ ∧ cone_eval x z (bracket_form τ d L) = 1) ↔ _
  rw [bracket_form_eval]
  rfl

theorem flag_slice_project [Finite σ]
    (h : covers_flags C (T + (base_pair b x).1.val) xs (base_pair b x).2 L) :
    (∃ z, (x,z) ∈ flag_slice T xs b d L) ↔ base_pair b x ∈ incidence_image C T xs k :=
  (projection_slice_iff flag_cone_scale bracket_form_degree (covers_flags_iff.mp h)).symm.trans
    (flag_projection_iff x)

theorem flag_slice_closed [Finite σ] [Finite τ] (ht : T ∈ C.g) :
    cone_closed (flag_slice T xs b d L) :=
  slice_closed (flag_cone_closed ht)

end BMSZ.Orbit.Eigenflag
