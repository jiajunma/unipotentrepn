import CombUnipotent.Orbit.Eigenflag.ProjectedRing

/-! # Restriction of the reduced image and its coordinate functions -/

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

/-- Class of an ambient polynomial on the open of Z. -/
def projected_class (T : Module.End ℂ V) (xs : DualPart) (k : ℕ)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (r : MvPolynomial τ ℂ) :
    MvPolynomial τ ℂ →ₐ[ℂ] projected_open T xs k b r :=
  (IsScalarTower.toAlgHom ℂ (projected_ring T xs k b) _).comp
    (Ideal.Quotient.mkₐ ℂ (image_equations T xs k b))

/-- Class of a function on the normalized slice after restriction. -/
abbrev restrict_slice [Finite σ] (T : Module.End ℂ V) (xs : DualPart)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (d : Brackets V k ≃ₗ[ℂ] (σ → ℂ))
    (L : Fin k → Dual ℂ V) (r : MvPolynomial τ ℂ) :
    flag_ring T xs b d L →ₐ[ℂ] slice_open T xs b d L r :=
  IsScalarTower.toAlgHom ℂ _ _

omit [FiniteDimensional ℂ V] in
theorem open_pullback_class [Finite σ] (u : MvPolynomial τ ℂ) :
    open_pullback T xs b d L r (projected_class T xs k b r u) =
      restrict_slice T xs b d L r (base_to_slice T xs b d L u) :=
  restrict_open_apply (projection_pullback T xs b d L)
    (Ideal.Quotient.mk _ r) (Ideal.Quotient.mk _ u)

/-- Bijectivity of the given homomorphism after localizing at
one element of its domain. -/
abbrev bijective_over {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) (s : R) :=
  Function.Bijective (Localization.awayMap f s)

theorem projected_restriction [Finite τ] [Finite σ] (ht : T ∈ C.g)
    (h : separates_over T xs b L r)
    (hf : finite_over (algebraMap (MvPolynomial τ ℂ) (flag_ring T xs b d L)) r)
    (hs : ∀ x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ, x s = (base_pair b x).2) :
    let u := open_pullback T xs b d L r
    u.toRingHom.Finite ∧ Function.Injective u ∧
      bijective_over u.toRingHom (projected_class T xs k b r s) :=
  finite_restricted_pullback (F := base_to_slice T xs b d L)
    (r := r) (s := s) (I := image_equations T xs k b) image_le_slice_kernel
    (fun _ he ↦ h.mul_mem (d := d) he) hf (slice_away_surjective ht h hs d)

end BMSZ.Orbit.Eigenflag
