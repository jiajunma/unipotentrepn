import CombUnipotent.Annihilator.LeadingSymbol
import CombUnipotent.Annihilator.TraceCentral
import CombUnipotent.Annihilator.WeightPairing

/-! # Symbols of entries in powers of the matrix of generators -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)

open LieAlgebra LieModule
variable (K : D.InvariantForm)
open Arrays
variable {ι : Type} (b : Basis ι ℂ B.b)
  {n : ℕ} {M : Fibre D.U} (e : Basis (Fin n) ℂ M.V)
  {t : Dual ℂ (B.Weight → ℂ)} {d : ℕ}

def matrixSymbol (ν : B.Weight) : Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toMatrix e e (M.d (D.gen (R.dualElement K ν).val))

theorem symbol_entry (i j : Fin n) (ν : B.Weight) :
    R.generatorSymbol (K.form.symm (coefficient e i j)) ν = R.matrixSymbol K e ν i j := by
  rw [matrixSymbol,LinearMap.toMatrix_apply]
  change ν (R.cartanProjection (K.form.symm (coefficient e i j))) =
    coefficient e i j (R.dualElement K ν).val
  rw [← R.dualElement_form K,K.symm,K.form.apply_symm_apply]

theorem symbol_power (h : Flag.Short t d) (k : ℕ) (l : List D.L)
    (hl : l.length + k ≤ d) (i j : Fin n) :
    t (R.topMap b (word D.gen l * (universalMatrix K e ^ k) i j)) =
      t (fun μ ↦ word R.generatorSymbol l μ * (R.matrixSymbol K e μ ^ k) i j) := by
  induction k generalizing l i with
  | zero =>
    by_cases he : i = j
    · subst j
      simpa using R.leading_symbol b h l (by simpa using hl)
    simp [he]
    exact (map_zero t).symm
  | succ k ih =>
    have he : (fun μ ↦ word R.generatorSymbol l μ *
        (R.matrixSymbol K e μ ^ (k+1)) i j) =
        ∑ m, fun μ ↦ word R.generatorSymbol (l++[K.form.symm (coefficient e i m)]) μ *
          (R.matrixSymbol K e μ ^ k) m j := by
      ext μ
      rw [pow_succ',Matrix.mul_apply,Finset.mul_sum,Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro m _
      rw [← mul_assoc,← R.symbol_entry]
      simp [word]
    rw [he,pow_succ',Matrix.mul_apply,Finset.mul_sum,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [← mul_assoc]
    simpa [word,universalMatrix] using ih (l++[K.form.symm (coefficient e i m)])
      (by rw [List.length_append,List.length_singleton]; omega) m

end Flag.Roots
end BMSZ.Counting.Continuation.AV
