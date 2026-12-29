import CombUnipotent.Annihilator.LeadingDistinct
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Complex.Basic

/-! # The coefficient of a uniquely attained sum
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Word
open scoped Classical

variable {I : Type} [Add I] {s t : Finset I} {a b : I}

theorem unique_coefficient (f g : I → ℂ) (ha : a ∈ s) (hb : b ∈ t)
    (hu : UniqueAdd s t a b) :
    ∑ i ∈ s, ∑ j ∈ t, f i * (g j * (if i+j = a+b then 1 else 0)) = f a * g b := by
  rw [← Finset.sum_product']
  rw [Finset.sum_eq_single_of_mem (a,b) (Finset.mem_product.mpr ⟨ha,hb⟩)]
  · simp
  · rintro ⟨i,j⟩ h hn
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp h
    simp [below_unique hu hi hj hn]

end BMSZ.Counting.Continuation.AV.Word
