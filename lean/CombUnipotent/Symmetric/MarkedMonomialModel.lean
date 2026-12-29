import CombUnipotent.Symmetric.MarkedDiagonal
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Complex exponentials on the diagonal torus and integral monomials -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan

def diagUnit (t : ℂ) : ℂˣ :=
  Units.mk0 (Complex.exp t) (Complex.exp_ne_zero _)

def coordRay {n : ℕ} (i : Fin n) (t : ℂ) : Fin n → ℂˣ :=
  Pi.mulSingle i (diagUnit t)

def complexRay {n : ℕ} (v : Fin n → ℂ) (t : ℂ) : Fin n → ℂˣ :=
  fun i ↦ diagUnit (t * v i)

def monomial {n : ℕ} (w : Fin n → ℤ) : (Fin n → ℂˣ) →* ℂ where
  toFun z := ∏ i, (z i : ℂ) ^ w i
  map_one' := by simp
  map_mul' z y := by simp [mul_zpow, Finset.prod_mul_distrib]

end BMSZ.Counting.Symmetric.Marked.Cartan
