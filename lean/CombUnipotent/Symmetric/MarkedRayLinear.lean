import CombUnipotent.Symmetric.MarkedRays
import CombUnipotent.Symmetric.MarkedScalarIrrep
import CombUnipotent.Symmetric.MarkedComplexify
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! # Real linearity and coefficient formulas along rays -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked
open BMSZ.Counting.Symmetric.Marked.Cartan.Complexification
open scoped ComplexConjugate

theorem rayRate_add {E : Type*} [AddCommGroup E] [Module ℝ E] (F : E → ℂ) (D : E → ℂ)
    (h₀ : F 0 = 1) (hm : ∀ x y, F (x + y) = F x * F y)
    (hd : ∀ x, HasDerivAt (fun t : ℝ ↦ F (t • x)) (D x) 0) (v w : E) :
    D (v + w) = D v + D w := by
  have h := (hd v).mul (hd w)
  simp only [zero_smul, h₀, mul_one, one_mul] at h
  apply (hd (v + w)).unique
  simp only [smul_add, hm]
  exact h

theorem rayRate_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (F : E → ℂ) (D : E → ℂ)
    (hd : ∀ x, HasDerivAt (fun t : ℝ ↦ F (t • x)) (D x) 0) (r : ℝ) (v : E) :
    D (r • v) = r • D v := by
  have hr : HasDerivAt (fun t : ℝ ↦ t * r) r 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const r
  apply (hd (r • v)).unique
  simp only [smul_smul]
  exact (hd v).scomp_of_eq 0 hr (by simp)

theorem motion_fixed_iff {n : ℕ} (x : Marked n) (u : Bool) (z : Fin n → ℂ) :
    (fun i ↦ if u then -conj (z (x.partner i)) else conj (z (x.partner i))) = z ↔
  z ∈ x.motions u := by
  change _ ↔ ∀ i, z (x.partner i) = if u then -conj (z i) else conj (z i)
  constructor
  · intro h i
    have hi := congrFun h (x.partner i)
    simp only [x.twice i] at hi
    exact hi.symm
  · intro h
    funext i
    have hi := h (x.partner i)
    simp only [x.twice i] at hi
    exact hi.symm

end BMSZ.Counting.Symmetric.Marked.Cartan
