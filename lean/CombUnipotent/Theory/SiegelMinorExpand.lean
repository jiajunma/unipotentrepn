import CombUnipotent.Theory.SiegelComponentRows

/-! # The forward step by expansion along the last column -/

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

/-- A minor in the first $r$ columns. Rows can be chosen independently
for each minor in a product of matrix coefficients. -/
def block (r : ℕ) (u : ℕ → ι) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun a j ↦ g (u a.val) j.val

def minor (r : ℕ) (u : ℕ → ι) : ℂ := (block g r u).det

def remove (u : ℕ → ι) (j : ℕ) (a : ℕ) := u (if a < j then a else a+1)

theorem erase (u : ℕ → ι) (j : Fin (r+1)) :
    (block g (r+1) u).submatrix j.succAbove (Fin.last r).succAbove =
      block g r (remove u j.val) := by
  ext i k
  simp only [Matrix.submatrix_apply,block,Matrix.of_apply,Fin.succAbove_last_apply,
    Fin.val_castSucc,remove]
  by_cases h : i.castSucc < j
  · rw [Fin.succAbove_of_castSucc_lt _ _ h,ite_eq_left (show i.val < j.val from h)]
    rfl
  rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h),
    ite_eq_right (show ¬ i.val < j.val from h)]
  rfl

theorem expand (r : ℕ) (u : ℕ → ι) :
    minor g (r+1) u = ∑ j : Fin (r+1), (-1:ℂ)^(j.val+r) * g (u j.val) r *
      minor g r (remove u j.val) := by
  rw [minor,Matrix.det_succ_column _ (Fin.last r)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [erase]
  rfl

end BMSZ.Theory.SiegelMinor
