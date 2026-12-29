import CombUnipotent.Orbit.Eigenflag.CompleteInvolution
import CombUnipotent.Orbit.Eigenflag.MinimalPermutation
import CombUnipotent.Orbit.Eigenflag.CartanOrdinary

/-! # Cartan action on the actual completed image and its minimal primes -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool}

variable {s : ℂ} {k i : ℕ}

open MvPolynomial

variable {τ : Type} [Finite τ] {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)}

/-- A scalar-preserving involution on the completed image
realizing the prescribed linear substitution on ordinary classes. -/
def cartan_action (T : Module.End ℂ V) (xs : DualPart) (k : ℕ)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ))
    (e : image_completion T xs k b ≃ₐ[ℂ] image_completion T xs k b) : Prop :=
  Function.Involutive e ∧ ∀ f, e (image_class T xs k b f) =
    image_class T xs k b (cartan_polynomial b f)

omit [FiniteDimensional ℂ V] in
theorem cartan_action.scalar {e : image_completion T xs k b ≃ₐ[ℂ] image_completion T xs k b}
    (he : cartan_action T xs k b e) {t : MvPolynomial τ ℂ} (ht : ∀ y, aeval (b y) t = y.2) :
    e (image_class T xs k b t) = image_class T xs k b t := by
  rw [he.2,cartan_polynomial_scalar ht]

/-- The actual completed image carries the Cartan involution.
It permutes its branches by contraction of their prime ideals. -/
theorem completed_cartan (xs : DualPart) (k : ℕ)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (ht : T ∈ C.p) :
    ∃ e : image_completion T xs k b ≃ₐ[ℂ] image_completion T xs k b,
      cartan_action T xs k b e ∧
      ∃ π : Equiv.Perm (minimalPrimes (image_completion T xs k b)),
        Function.Involutive π ∧ ∀ p, (π p).val = p.val.comap e.toRingEquiv.toRingHom := by
  obtain ⟨f,hf,hp,hi⟩ := cartan_ordinary xs k b ht
  obtain ⟨e,he,ho⟩ := complete_involution hf hi
  refine ⟨e,⟨he,fun a ↦ ?_⟩,minimal_permutation (f := e.toRingEquiv.toRingHom) he⟩
  exact (ho (Ideal.Quotient.mk _ a)).trans
    (congrArg (AdicCompletion.of _ _) (hp a))

end BMSZ.Orbit.Eigenflag
