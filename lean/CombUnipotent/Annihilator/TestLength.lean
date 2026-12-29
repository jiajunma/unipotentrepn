import CombUnipotent.Annihilator.Quotients
import Mathlib.RingTheory.FiniteLength

/-! # Detecting every proper interval by one finite-dimensional subspace
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Composition
open Module Wall
open scoped Classical

variable {R V : Type} [Ring R] [Algebra ℂ R] [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]

theorem of_test_space (W : Submodule ℂ V) (hf : FiniteDimensional ℂ W)
    (h : ∀ U U' : Submodule R V, U < U' → ∃ x : V, x ∈ W ∧ x ∈ U' ∧ x ∉ U) :
  IsFiniteLength R V := by
  letI : FiniteDimensional ℂ W := hf
  let f : Submodule R V → Submodule ℂ W :=
    fun U => (U.restrictScalars ℂ).comap W.subtype
  have hf_strict : StrictMono f := by
    intro U U' hUU'
    refine lt_of_le_not_ge ?_ ?_
    · intro x hx
      change (x : V) ∈ U at hx
      change (x : V) ∈ U'
      exact (le_of_lt hUU') hx
    · intro hge
      obtain ⟨x, hxW, hxU', hxU⟩ := h U U' hUU'
      have hx' : (⟨x, hxW⟩ : W) ∈ f U' := by
        change x ∈ U'
        exact hxU'
      have hx'' : (⟨x, hxW⟩ : W) ∈ f U := hge hx'
      change x ∈ U at hx''
      exact hxU hx''
  rw [isFiniteLength_iff_isNoetherian_isArtinian, isNoetherian_iff]
  exact ⟨hf_strict.wellFoundedGT, hf_strict.wellFoundedLT⟩

end BMSZ.Counting.Continuation.AV.Composition
