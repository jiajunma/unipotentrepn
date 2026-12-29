import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Singular polynomial matrices stay singular at zero
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.StringOperator
open Module Polynomial
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]

theorem singular_at_zero (P : Matrix I I ℂ[X]) (t : ℕ → ℂ) (ht : Function.Injective t)
  (h : ∀ n, ∃ v : I → ℂ, v ≠ 0 ∧ (P.map (Polynomial.eval (t n))).mulVec v = 0) :
  (P.map (Polynomial.eval 0)).det = 0 := by
  have hdet (z : ℂ) : (P.map (Polynomial.eval z)).det = Polynomial.eval z P.det := by
    exact ((Polynomial.evalRingHom z).map_det P).symm
  have hroot (n : ℕ) : Polynomial.eval (t n) P.det = 0 := by
    rw [← hdet (t n)]
    obtain ⟨v, hv, hMv⟩ := h n
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hMv⟩
  have hP : P.det = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.infinite_range_of_injective ht).mono ?_
    rintro x ⟨n, rfl⟩
    exact hroot n
  rw [hdet 0, hP]
  simp

end BMSZ.Counting.Continuation.AV.StringOperator
