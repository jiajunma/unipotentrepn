import CombUnipotent.LeviExtension.WindowWordProduct
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # Products of two window words remain in the window range -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {A K : Type} [Ring A] [Algebra ℂ A] [Group K]
    (U : Subalgebra ℂ A) (r : K →* A)

/-- Products of two window words remain in the window range. -/
theorem window_word_multiply
    (hc : ∀ k : K, ∀ u : U, r k * (u : A) * r k⁻¹ ∈ U)
    (a b : A)
    (ha : a ∈ Set.range (fun z : U × K ↦ (z.1 : A) * r z.2))
    (hb : b ∈ Set.range (fun z : U × K ↦ (z.1 : A) * r z.2)) :
    a * b ∈ Set.range (fun z : U × K ↦ (z.1 : A) * r z.2) := by
  rcases ha with ⟨⟨u₁, k₁⟩, ha'⟩
  rcases hb with ⟨⟨u₂, k₂⟩, hb'⟩
  rw [← ha', ← hb']
  exact window_word_product (U := U) (r := r) hc u₁ u₂ k₁ k₂

end BMSZ.Theory.LeviExtension.CompactBase
