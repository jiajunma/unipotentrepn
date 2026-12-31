import CombUnipotent.LeviExtension.CharacterTensorExtend
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # The kernel quotient lift of x is injective -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ Ω]
    (P : Ideal A) (Q : Ideal B) (f : A →ₐ[ℂ] B) (x : A →ₐ[ℂ] Ω)

/-- The kernel quotient lift of x is injective. -/
theorem geometric_fibre_injective (hP : RingHom.ker x.toRingHom = P) : ∃ y : (A ⧸ P) →ₐ[ℂ] Ω, Function.Injective y ∧ ∀ a, y (Ideal.Quotient.mk P a) = x a := by
  have hker : P ≤ RingHom.ker x.toRingHom := by
    rw [hP]
  let g : (A ⧸ P) →ₐ[ℂ] Ω := Ideal.Quotient.liftₐ P x hker
  have hg_inj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g.toRingHom).2
    intro z hz
    change g z = 0 at hz
    obtain ⟨a, ha⟩ := (Ideal.Quotient.mk_surjective (I := P)) z
    subst z
    change x a = 0 at hz
    have haP : a ∈ P := by
      rw [← hP]
      change x.toRingHom a = 0
      exact hz
    exact (Ideal.Quotient.eq_zero_iff_mem).2 haP
  have hg_classes : ∀ a : A, g (Ideal.Quotient.mk P a) = x a := by
    intro a
    rfl
  exact ⟨g, hg_inj, hg_classes⟩

end BMSZ.Theory.LeviExtension.Effective
