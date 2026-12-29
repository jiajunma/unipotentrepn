import CombUnipotent.Orbit.Eigenflag.RestrictedPullback
import CombUnipotent.Orbit.Eigenflag.SliceAway

/-! # Reduced coordinate rings and their restriction to a principal open -/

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

/-- Coordinate ring of the actual reduced eigenflag image Z. -/
abbrev projected_ring (T : Module.End ℂ V) (xs : DualPart) (k : ℕ)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) :=
  MvPolynomial τ ℂ ⧸ image_equations T xs k b

abbrev base_to_slice [Finite σ] (T : Module.End ℂ V) (xs : DualPart)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (d : Brackets V k ≃ₗ[ℂ] (σ → ℂ))
    (L : Fin k → Dual ℂ V) :
    MvPolynomial τ ℂ →ₐ[ℂ] flag_ring T xs b d L :=
  IsScalarTower.toAlgHom ℂ _ _

/-- The morphism from the normalized slice to Z, before restricting
to the open where every flag admits this normalization. -/
def projection_pullback [Finite σ] (T : Module.End ℂ V) (xs : DualPart)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (d : Brackets V k ≃ₗ[ℂ] (σ → ℂ))
    (L : Fin k → Dual ℂ V) :
    projected_ring T xs k b →ₐ[ℂ] flag_ring T xs b d L :=
  image_pullback (base_to_slice T xs b d L) image_le_slice_kernel

omit [FiniteDimensional ℂ V] in
theorem projection_pullback_mk [Finite σ] (u : MvPolynomial τ ℂ) :
    projection_pullback T xs b d L (Ideal.Quotient.mk _ u) =
      algebraMap (MvPolynomial τ ℂ) (flag_ring T xs b d L) u := rfl

/-- The support algebra on the chosen principal open. -/
abbrev projected_open (T : Module.End ℂ V) (xs : DualPart) (k : ℕ)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (r : MvPolynomial τ ℂ) :=
  Localization.Away (Ideal.Quotient.mk (image_equations T xs k b) r)

abbrev slice_open [Finite σ] (T : Module.End ℂ V) (xs : DualPart)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (d : Brackets V k ≃ₗ[ℂ] (σ → ℂ))
    (L : Fin k → Dual ℂ V) (r : MvPolynomial τ ℂ) :=
  Localization.Away (base_to_slice T xs b d L r)

abbrev open_pullback [Finite σ] (T : Module.End ℂ V) (xs : DualPart)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (d : Brackets V k ≃ₗ[ℂ] (σ → ℂ))
    (L : Fin k → Dual ℂ V) (r : MvPolynomial τ ℂ) :
    projected_open T xs k b r →ₐ[ℂ] slice_open T xs b d L r :=
  restrict_open (projection_pullback T xs b d L) (Ideal.Quotient.mk _ r)

end BMSZ.Orbit.Eigenflag
