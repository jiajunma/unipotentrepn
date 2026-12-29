import CombUnipotent.Symmetric.MarkedEntryTests
import CombUnipotent.Symmetric.MarkedEntryAlgebra

/-! # Differentiating an inverse entry by subtracting the identity matrix -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV

variable {A : SmoothGroup} {V : Type} [AddCommGroup V] [Module ℂ V]
  (g : A.G →* V ≃ₗ[ℂ] V) (T : A.lie → End ℂ V)

/-- The only derivative assumption concerns the defining representation. -/
def EntryDifferentials : Prop :=
  ∀ X v (L : Dual ℂ V), A.Differential X (fun a ↦ L (g a v)) (L (T X v))

variable (h : EntryDifferentials g T)

include h in
theorem entry_difference_differential (X : A.lie) (v w : V) (L P : Dual ℂ V) :
    A.Differential X (fun a ↦ P ((g a)⁻¹ v) * (L (g a w) - L w))
      (P v * L (T X w)) := by
  have hi : ∃ z, A.Differential X (fun a ↦ P ((g a)⁻¹ v)) z := by
    simpa only [map_inv] using complex_smooth_inverse X (h X v P)
  have hq : A.Differential X (fun a ↦ L (g a w) - L w) (L (T X w)) := by
    simpa only [sub_zero] using
      complex_differential_sub X (h X w L) (complex_differential_const X (L w))
  have hz : L (g 1 w) - L w = 0 := by rw [map_one]; exact sub_self _
  have ht := differential_vanishing_factor X hi hq hz
  rw [map_one, inv_one] at ht
  exact ht

variable [FiniteDimensional ℂ V]

include h in
theorem inverse_entry_differential (X : A.lie) (v : V) (L : Dual ℂ V) :
    A.Differential X (fun a ↦ L ((g a)⁻¹ v)) (-L (T X v)) := by
  let B := Module.finBasis ℂ V
  let f := fun i (a : A.G) ↦ B.coord i ((g a)⁻¹ v) * (L (g a (B i)) - L (B i))
  have hs := complex_differential_sum X Finset.univ f
    (fun i ↦ B.coord i v * L (T X (B i)))
    (fun i ↦ entry_difference_differential g T h X v (B i) L (B.coord i))
  rw [matrix_dual_expansion] at hs
  have hf : (fun a ↦ L ((g a)⁻¹ v)) = (fun a ↦ L v - ∑ i, f i a) :=
    funext fun a ↦ matrix_inverse_difference B v L (g a)
  rw [hf]
  simpa only [zero_sub] using
    complex_differential_sub X (complex_differential_const X (L v)) hs

end BMSZ.Counting.Symmetric.Marked.Cartan
