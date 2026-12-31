import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # Union generators are single-factor products -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {A K : Type} [Ring A] [Algebra ℂ A] [Group K]
    (U : Subalgebra ℂ A) (r : K →* A)

/-- Union generators are single-factor products. -/
theorem window_word_inclusion (U : Subalgebra ℂ A) (r : K →* A) :
    ((U : Set A) ∪ Set.range r) ⊆ Set.range (fun z : U × K ↦ (z.1 : A) * r z.2) := by
  rintro x (hxu | hxr)
  · exact ⟨(⟨x, hxu⟩, 1), by simp⟩
  · obtain ⟨k, rfl⟩ := hxr
    exact ⟨((1 : U), k), by simp⟩

end BMSZ.Theory.LeviExtension.CompactBase
