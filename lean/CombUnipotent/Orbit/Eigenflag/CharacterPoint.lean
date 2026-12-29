import CombUnipotent.Orbit.Eigenflag.SliceCharacter

/-! # Every complex character above the centre comes from the normalized fibre -/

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

variable {r s q : MvPolynomial τ ℂ}

variable [Finite σ] {p : projected_open T xs k b r →ₐ[ℂ] ℂ}
  {u : slice_open T xs b d L r →ₐ[ℂ] ℂ}

omit [FiniteDimensional ℂ V] in
theorem slice_character_projects
    (hp : ∀ f, p (projected_class T xs k b r f) = x f)
    (hu : ∀ f, u (slice_class T xs b d L r f) = cone_eval x z f) :
    u.comp (open_pullback T xs b d L r) = p := by
  apply projected_character_ext
  intro f
  rw [AlgHom.comp_apply,← slice_class_C,hu,cone_eval_C,hp]

/-- Each complex character above the prescribed base character
is evaluation at an actual normalized tensor. -/
theorem slice_character_point [Finite τ] (ht : T ∈ C.g)
    (hp : ∀ f, p (projected_class T xs k b r f) = x f)
    (hu : u.comp (open_pullback T xs b d L r) = p) :
    ∃ z, (x,z) ∈ flag_slice T xs b d L ∧
      ∀ f, u (slice_class T xs b d L r f) = cone_eval x z f := by
  let w := u.comp (slice_class T xs b d L r)
  have hw (a) : w (MvPolynomial.C a) = x a := by
    rw [show w (MvPolynomial.C a) = u (slice_class T xs b d L r (MvPolynomial.C a)) from rfl,
      slice_class_C,← AlgHom.comp_apply,hu,hp]
  have he := cone_eval_ext w hw
  refine ⟨_,flag_slice_closed ht x _ ?_,fun f ↦ DFunLike.congr_fun he f⟩
  intro f hf
  have hz : slice_class T xs b d L r f = 0 :=
    (congrArg (restrict_slice T xs b d L r)
      (Ideal.Quotient.eq_zero_iff_mem.mpr hf)).trans (map_zero _)
  change cone_eval x (fun i ↦ w (X i)) f = 0
  rw [← he]
  exact (congrArg u hz).trans (map_zero _)

end BMSZ.Orbit.Eigenflag
