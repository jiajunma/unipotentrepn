import CombUnipotent.Orbit.Eigenflag.ProjectedCharacter

/-! # Characters of the open slice from normalized tensors -/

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

/-- Ordinary relative polynomials as functions on the principal
open of the reduced slice. -/
def slice_class [Finite σ] (T : Module.End ℂ V) (xs : DualPart)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (d : Brackets V k ≃ₗ[ℂ] (σ → ℂ))
    (L : Fin k → Dual ℂ V) (r : MvPolynomial τ ℂ) :
    MvPolynomial σ (MvPolynomial τ ℂ) →ₐ[ℂ] slice_open T xs b d L r :=
  (restrict_slice T xs b d L r).comp
    (Ideal.Quotient.mkₐ ℂ (cone_equations (flag_slice T xs b d L)))

omit [FiniteDimensional ℂ V] in
theorem slice_class_C [Finite σ] (u : MvPolynomial τ ℂ) :
    slice_class T xs b d L r (MvPolynomial.C u) =
      open_pullback T xs b d L r (projected_class T xs k b r u) :=
  (open_pullback_class u).symm

omit [FiniteDimensional ℂ V] in
theorem slice_character_ext [Finite σ] {u v : slice_open T xs b d L r →ₐ[ℂ] ℂ}
    (he : ∀ p, u (slice_class T xs b d L r p) = v (slice_class T xs b d L r p)) :
    u = v :=
  character_quotient_open_ext (I := cone_equations (flag_slice T xs b d L))
    (s := MvPolynomial.C r) he

omit [FiniteDimensional ℂ V] in
theorem slice_character_exists [Finite σ] (hz : (x,z) ∈ flag_slice T xs b d L)
    (hr : x r ≠ 0) :
    ∃ u : slice_open T xs b d L r →ₐ[ℂ] ℂ, ∀ p, u (slice_class T xs b d L r p) =
      cone_eval x z p := by
  have hu : cone_eval x z (MvPolynomial.C r) ≠ 0 := by rwa [cone_eval_C]
  exact ⟨_,quotient_character_apply (point_on_cone hz) hu⟩

end BMSZ.Orbit.Eigenflag
