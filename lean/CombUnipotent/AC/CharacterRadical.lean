import CombUnipotent.AC.OrbitNullstellensatz
import CombUnipotent.Annihilator.PBW

/-! # The radical test through complex characters of a finite type algebra -/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Module MvPolynomial Counting.Continuation
open scoped Classical

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {L M : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup M] [Module ℂ M]
  (K : Ideal A) (X : L →ₗ[ℂ] A) (Y : M →ₗ[ℂ] A)

theorem character_radical [Algebra.FiniteType ℂ A] (a : A)
    (h : ∀ χ : A →ₐ[ℂ] ℂ, K ≤ RingHom.ker χ.toRingHom → χ a = 0) :
    ∃ n : ℕ, a^n ∈ K := by
  change a ∈ K.radical
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℂ)
  rw [Ideal.radical_eq_jacobson,Ideal.jacobson,Ideal.mem_sInf]
  rintro J ⟨hj,hm⟩
  obtain ⟨χ,rfl⟩ := Orbit.point_of_maximal (k := ℂ) J hm
  exact h χ hj

theorem character_polynomial (χ : A →ₐ[ℂ] ℂ) (p : MvPolynomial L ℂ) :
    χ (aeval X p) = eval (χ.toLinearMap.comp X) p := by
  have e : χ.comp (aeval X) = aeval (χ.toLinearMap.comp X) := by
    ext x
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    rfl
  exact DFunLike.congr_fun e p

/-- The target point kills a polynomial as soon as it kills a power.
The fibre may have nilpotents, and the ideal may be the whole algebra. -/
theorem character_closure [Algebra.FiniteType ℂ A] (ξ : Dual ℂ L)
    (ht : ∀ p : MvPolynomial L ℂ, aeval X p ∈ K → eval ξ p = 0) :
    ξ ∈ AV.closure {η | ∃ χ : A →ₐ[ℂ] ℂ,
      K ≤ RingHom.ker χ.toRingHom ∧ χ.toLinearMap.comp X = η} := by
  intro p hp
  obtain ⟨n,hn⟩ := character_radical K (aeval X p) fun χ hχ ↦ by
    rw [character_polynomial]
    exact hp _ ⟨χ,hχ,rfl⟩
  have hv := ht (p^n) (by rw [map_pow]; exact hn)
  rw [map_pow] at hv
  exact eq_zero_of_pow_eq_zero hv

end BMSZ.AC.IdealTransfer
