import CombUnipotent.LeviExtension.CharacterTensorExtend
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Composition through the quotient map gives the required restriction -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ Ω]
    (P : Ideal A) (Q : Ideal B) (f : A →ₐ[ℂ] B) (x : A →ₐ[ℂ] Ω)

/-- Composition through the quotient map gives the required restriction. -/
theorem geometric_fibre_restrict
    (g : (A ⧸ P) →ₐ[ℂ] (B ⧸ Q))
    (y : (A ⧸ P) →ₐ[ℂ] Ω)
    (hg : ∀ a : A, g ((Ideal.Quotient.mkₐ ℂ P) a) = (Ideal.Quotient.mkₐ ℂ Q) (f a))
    (hy : ∀ a : A, y ((Ideal.Quotient.mkₐ ℂ P) a) = x a)
    (w : (B ⧸ Q) →ₐ[ℂ] Ω)
    (hw : ∀ z : A ⧸ P, w (g z) = y z) :
    ∃ v : B →ₐ[ℂ] Ω, ∀ a : A, v (f a) = x a := by
  refine ⟨w.comp (Ideal.Quotient.mkₐ ℂ Q), ?_⟩
  intro a
  calc
    (w.comp (Ideal.Quotient.mkₐ ℂ Q)) (f a)
        = w ((Ideal.Quotient.mkₐ ℂ Q) (f a)) := rfl
    _ = w (g ((Ideal.Quotient.mkₐ ℂ P) a)) := by rw [← hg a]
    _ = y ((Ideal.Quotient.mkₐ ℂ P) a) := hw _
    _ = x a := hy a

end BMSZ.Theory.LeviExtension.Effective
