import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

/-! # Computing a two-column determinant in the ambient basis -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Function

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (B : Basis (Fin n) ℂ V) {i j : Fin n} (h : i ≠ j)

include h in
theorem det_two_columns (a b c d : ℂ) :
    B.det (update (update (⇑B) j (b • B i + d • B j)) i (a • B i + c • B j)) =
      a * d - b * c := by
  have hs := B.det.map_swap B h
  rw [Equiv.comp_swap_eq_update, B.det_self] at hs
  rw [AlternatingMap.map_update_add, AlternatingMap.map_update_smul,
    AlternatingMap.map_update_smul, update_comm h.symm _ (B i) (⇑B),
    update_comm h.symm _ (B j) (⇑B)]
  simp only [AlternatingMap.map_update_add, AlternatingMap.map_update_smul,
    B.det.map_update_update B h, smul_eq_mul]
  rw [update_comm h (B j) (B i) (⇑B), hs, update_eq_self, update_eq_self, B.det_self]
  ring

include h in
theorem det_plane_of_basis (f : End ℂ V) (a b c d : ℂ)
    (hi : f (B i) = a • B i + c • B j) (hj : f (B j) = b • B i + d • B j)
    (ho : ∀ k, k ≠ i → k ≠ j → f (B k) = B k) :
    LinearMap.det f = a * d - b * c := by
  have he : f ∘ B = update (update (⇑B) j (b • B i + d • B j)) i
      (a • B i + c • B j) := by
    funext k
    by_cases hki : k = i
    · subst k
      rw [comp_apply, hi, update_self]
    rw [comp_apply, update_of_ne hki]
    by_cases hkj : k = j
    · subst k
      rw [hj, update_self]
    rw [update_of_ne hkj, ho k hki hkj]
  have hd := B.det_comp f B
  rw [he, det_two_columns B h, B.det_self, mul_one] at hd
  exact hd.symm

end BMSZ.Counting.Symmetric.Marked.Cartan
