import CombUnipotent.LeviExtension.CharacterTensorExtend
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # The quotient is finite type over ℂ -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ Ω]
    (P : Ideal A) (Q : Ideal B) (f : A →ₐ[ℂ] B) (x : A →ₐ[ℂ] Ω)

/-- The quotient is finite type over ℂ. -/
theorem geometric_fibre_finite [Algebra.FiniteType ℂ B] : Algebra.FiniteType ℂ (B ⧸ Q) := by
  let q : B →ₐ[ℂ] (B ⧸ Q) := Ideal.Quotient.mkₐ ℂ Q
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨b, ?_⟩
    change Ideal.Quotient.mk Q b = y
    exact hb
  exact Algebra.FiniteType.of_surjective q hq

end BMSZ.Theory.LeviExtension.Effective
