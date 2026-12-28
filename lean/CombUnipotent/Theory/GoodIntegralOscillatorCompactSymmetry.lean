import CombUnipotent.Theory.GoodIntegralOscillatorCompactGap

/-! # Hermitian symmetry of the determinant-shifted Casimir -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Compact.Casimir
open Pf

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

theorem adjoint (a : ℤ) (r t : Point (Fin n)) :
    pairing (act a r t p) q = pairing p (act a t r q) := by
  by_cases he : r = t
  · subst t
    have h (b c d : Poly (Slot (Fin n))) :
        pairing (b - c) d = pairing b d - pairing c d := by
      rw [eq_sub_iff_add_eq,← add_left,sub_add_cancel]
    have h' (b c d : Poly (Slot (Fin n))) :
        pairing b (c - d) = pairing b c - pairing b d := by
      rw [eq_sub_iff_add_eq,← add_right,sub_add_cancel]
    simp only [act,ite_true,h,h',smul_left,smul_right,map_add,map_intCast,map_natCast]
    rw [field_transpose,opposite_row]
  rw [act,ite_eq_right he,act,ite_eq_right (Ne.symm he),field_transpose,opposite_row]

theorem self (a : ℤ) : pairing (operator n a p) q = pairing p (operator n a q) := by
  simp only [operator,sum_left,sum_right]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [adjoint,adjoint]

theorem preserves {U : Submodule ℂ (Poly (Slot (Fin n)))} (hu : Proj.Stable U)
    (a : ℤ) (hp : p ∈ U) : operator n a p ∈ U := by
  have he (r t : Point (Fin n)) {p} (h : p ∈ U) : act a r t p ∈ U := by
    unfold act
    split
    · exact U.sub_mem (hu _ _ _ h) (U.smul_mem _ h)
    exact hu _ _ _ h
  exact U.sum_mem fun r _ ↦ U.sum_mem fun t _ ↦ he r t (he t r hp)

end Skew.Compact.Casimir
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
