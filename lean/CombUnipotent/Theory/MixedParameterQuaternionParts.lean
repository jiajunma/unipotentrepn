import Mathlib.Analysis.Quaternion
import Mathlib.Tactic.Ring

/-! # The two complex coordinates in quaternion multiplication -/

noncomputable section

namespace BMSZ.Theory.MixedParameter.Scalar
open scoped ComplexConjugate

def first (a : Quaternion ℝ) : ℂ := ⟨a.re,a.imI⟩
def second (a : Quaternion ℝ) : ℂ := ⟨a.imJ,a.imK⟩

theorem first_mul (a b : Quaternion ℝ) :
    first (a*b) = first a * first b - second a * conj (second b) := by
  apply Complex.ext <;> simp [first,second] <;> ring

theorem second_mul (a b : Quaternion ℝ) :
    second (a*b) = first a * second b + second a * conj (first b) := by
  apply Complex.ext <;> simp [first,second] <;> ring

end BMSZ.Theory.MixedParameter.Scalar
