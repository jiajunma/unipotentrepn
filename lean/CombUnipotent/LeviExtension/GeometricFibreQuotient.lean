import CombUnipotent.LeviExtension.CharacterTensorExtend
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # The induced quotient map is an injective ℂ-algebra homomorphism -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ Ω]
    (P : Ideal A) (Q : Ideal B) (f : A →ₐ[ℂ] B) (x : A →ₐ[ℂ] Ω)

/-- The induced quotient map is an injective ℂ-algebra homomorphism. -/
theorem geometric_fibre_quotient (hQ : Q.comap f.toRingHom = P) :
    ∃ g : (A ⧸ P) →ₐ[ℂ] (B ⧸ Q),
      Function.Injective g ∧ ∀ a : A, g (Ideal.Quotient.mk P a) = Ideal.Quotient.mk Q (f a) := by
  have hmem : ∀ a : A, f a ∈ Q ↔ a ∈ P := by
    intro a
    rw [← hQ]
    rfl
  let Φ : A →ₐ[ℂ] (B ⧸ Q) := (Ideal.Quotient.mkₐ ℂ Q).comp f
  have hΦ : ∀ a ∈ P, Φ a = 0 := by
    intro a ha
    change Ideal.Quotient.mk Q (f a) = 0
    exact (Ideal.Quotient.eq_zero_iff_mem).2 ((hmem a).2 ha)
  let g : (A ⧸ P) →ₐ[ℂ] (B ⧸ Q) := Ideal.Quotient.liftₐ P Φ hΦ
  have hg : ∀ a : A, g (Ideal.Quotient.mk P a) = Ideal.Quotient.mk Q (f a) := by
    intro a
    rfl
  refine ⟨g, ?_, hg⟩
  have hzero : ∀ z : A ⧸ P, g z = 0 → z = 0 := by
    intro z hz
    obtain ⟨a, ha⟩ := (Ideal.Quotient.mk_surjective (I := P)) z
    subst z
    rw [hg] at hz
    have hfa : f a ∈ Q := (Ideal.Quotient.eq_zero_iff_mem).1 hz
    exact (Ideal.Quotient.eq_zero_iff_mem).2 ((hmem a).1 hfa)
  intro u v huv
  have hsub : g (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  exact sub_eq_zero.mp (hzero (u - v) hsub)

end BMSZ.Theory.LeviExtension.Effective
