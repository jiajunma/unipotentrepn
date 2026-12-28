import CombUnipotent.Theory.SiegelMinorExpand

/-! # The reverse step by contraction with an orthonormal column -/

noncomputable section

namespace BMSZ.Theory.SiegelMinor
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

variable {ι : Type} {r : ℕ} (g : Matrix ι ℕ ℂ)

def append (u : ℕ → ι) (r : ℕ) (v : ι) (a : ℕ) := if a = r then v else u a

/-- Append a row and expand along it. The other rows do not
depend on the appended index. -/
theorem row (r : ℕ) (u : ℕ → ι) (v : ι) :
    minor g (r+1) (append u r v) = ∑ j : Fin (r+1),
      (-1:ℂ)^(r+j.val) * g v j.val *
        ((block g (r+1) u).submatrix Fin.castSucc j.succAbove).det := by
  rw [minor,Matrix.det_succ_row _ (Fin.last r)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have he : (block g (r+1) (append u r v)).submatrix (Fin.last r).succAbove j.succAbove =
      (block g (r+1) u).submatrix Fin.castSucc j.succAbove := by
    ext a b
    simp only [block,Matrix.submatrix_apply,Matrix.of_apply,Fin.succAbove_last_apply,
      Fin.val_castSucc,append,ite_eq_right a.isLt.ne]
  rw [he]
  simp only [block,Matrix.of_apply,Fin.val_last,append,↓reduceIte]

variable [Fintype ι]

theorem contract (r : ℕ) (u : ℕ → ι)
    (ho : ∀ j ≤ r, ∑ v : ι, conj (g v r) * g v j = if r = j then 1 else 0) :
    minor g r u =
      ∑ v : ι, conj (g v r) * minor g (r+1) (append u r v) := by
  simp only [row,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_eq_single (Fin.last r)]
  · have he : (block g (r+1) u).submatrix Fin.castSucc (Fin.last r).succAbove =
        block g r u := by
      rw [Fin.succAbove_last]
      rfl
    have hp : (-1:ℂ)^(r+r) = 1 := by rw [← two_mul,pow_mul]; simp
    simp only [he,Fin.val_last,hp,one_mul,← mul_assoc,← Finset.sum_mul,ho r le_rfl,
      ↓reduceIte]
    rfl
  · intro j _ hj
    have he (v) : conj (g v r) * ((-1:ℂ)^(r+j.val) * g v j.val *
        ((block g (r+1) u).submatrix Fin.castSucc j.succAbove).det) =
        conj (g v r) * g v j.val *
          ((-1:ℂ)^(r+j.val) * ((block g (r+1) u).submatrix Fin.castSucc j.succAbove).det) := by
      ring
    have hn : r ≠ j.val := fun e ↦ hj (Fin.ext e.symm)
    simp only [he,← Finset.sum_mul,ho j.val (by omega),ite_eq_right hn,zero_mul]
  simp

end BMSZ.Theory.SiegelMinor
