import CombUnipotent.Orbit.Eigenflag.FiniteImageInclusion
import CombUnipotent.Orbit.Eigenflag.QuotientCharacter

/-! # Evaluation at the distinguished character on the projected open -/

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

/-- Evaluation on the projected open at an actual point in the
image with nonvanishing chart denominator. -/
def projected_character [Finite τ] (ht : T ∈ C.g)
    (hx : base_pair b x ∈ incidence_image C T xs k) (hr : x r ≠ 0) :
    projected_open T xs k b r →ₐ[ℂ] ℂ :=
  quotient_character ((image_point ht).mpr hx) hr

theorem projected_character_apply [Finite τ] (ht : T ∈ C.g)
    (hx : base_pair b x ∈ incidence_image C T xs k) (hr : x r ≠ 0) (u : MvPolynomial τ ℂ) :
    projected_character ht hx hr (projected_class T xs k b r u) = x u :=
  quotient_character_apply ((image_point ht).mpr hx) hr u

omit [FiniteDimensional ℂ V] in
theorem projected_character_ext {u v : projected_open T xs k b r →ₐ[ℂ] ℂ}
    (he : ∀ f, u (projected_class T xs k b r f) = v (projected_class T xs k b r f)) :
    u = v := character_quotient_open_ext he

/-- Centre the base at the given top matrix. The existence
of any admissible plane puts the centre in the actual image. -/
theorem centre_character [Finite τ] (ht : T ∈ C.g)
    (hr : aeval (b 0) r = 1) (hP : admissible C T xs k P) :
    ∃ p : projected_open T xs k b r →ₐ[ℂ] ℂ, ∀ f, p (projected_class T xs k b r f) =
      aeval (b 0) f := by
  have hx : base_pair b (aeval (b 0)) ∈ incidence_image C T xs k := by
    rw [base_pair_eval]
    refine ⟨P,?_⟩
    rw [Prod.fst_zero,Prod.snd_zero,Submodule.coe_zero,add_zero]
    exact (incidence_zero ht).mpr hP
  have hu : aeval (b 0) r ≠ 0 := hr ▸ one_ne_zero
  exact ⟨_,projected_character_apply ht hx hu⟩

end BMSZ.Orbit.Eigenflag
