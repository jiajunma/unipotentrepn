import CombUnipotent.AC.CharacterRadical

/-! # An image bound in the polynomial topology on the actual dual spaces -/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Module MvPolynomial Counting.Continuation
open scoped Classical

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {L M : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup M] [Module ℂ M]
  (K : Ideal A) (X : L →ₗ[ℂ] A) (Y : M →ₗ[ℂ] A)

variable [Algebra.FiniteType ℂ A] {E : Type}
  (x : E → Dual ℂ L) (y : E → Dual ℂ M) (S : Set (Dual ℂ M))

/-- Only characters annihilating the ideal need geometric representatives. -/
theorem character_image
    (points : ∀ χ : A →ₐ[ℂ] ℂ, K ≤ RingHom.ker χ.toRingHom →
      ∃ f : E, χ.toLinearMap.comp X = x f ∧ χ.toLinearMap.comp Y = y f)
    (source : ∀ χ : A →ₐ[ℂ] ℂ, K ≤ RingHom.ker χ.toRingHom → χ.toLinearMap.comp Y ∈ S)
    (ξ : Dual ℂ L) (target : ∀ p : MvPolynomial L ℂ, aeval X p ∈ K → eval ξ p = 0) :
    ξ ∈ AV.closure (x '' {f | y f ∈ S}) := by
  intro p hp
  apply character_closure K X ξ target p
  rintro _ ⟨χ,hχ,rfl⟩
  obtain ⟨f,ex,ey⟩ := points χ hχ
  exact hp _ ⟨f,show y f ∈ S from ey ▸ source χ hχ,ex.symm⟩

theorem character_variety {R : Type} [Ring R] [Algebra ℂ R] (P : AV.PBW L R)
    (I : TwoSidedIdeal R)
    (points : ∀ χ : A →ₐ[ℂ] ℂ, K ≤ RingHom.ker χ.toRingHom →
      ∃ f : E, χ.toLinearMap.comp X = x f ∧ χ.toLinearMap.comp Y = y f)
    (source : ∀ χ : A →ₐ[ℂ] ℂ, K ≤ RingHom.ker χ.toRingHom → χ.toLinearMap.comp Y ∈ S)
    (target : ∀ ξ ∈ P.variety I, ∀ p : MvPolynomial L ℂ, aeval X p ∈ K → eval ξ p = 0) :
    P.variety I ⊆ AV.closure (x '' {f | y f ∈ S}) :=
  fun ξ hξ ↦ character_image K X Y x y S points source ξ (target ξ hξ)

end BMSZ.AC.IdealTransfer
