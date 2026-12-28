import CombUnipotent.Theory.SiegelInfinitesimalCurve

/-! # Intrinsic differentiation of the regular action -/

noncomputable section

namespace BMSZ.Theory.SiegelInfinitesimal
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open SiegelPolynomial SiegelHighest
open scoped ContDiff

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

variable {P : Mat m → ℂ} {X Y Z : Mat m}

def path (s : Bool) (h : Real Q X) (A : H Q) (t : ℝ) : H Q :=
  if s then A * h.curve t else h.curve t * A

theorem path_zero (s : Bool) (h : Real Q X) (A : H Q) : path s h A 0 = A := by
  cases s <;> simp [path,h.zero]

theorem tangent (s : Bool) (h : Real Q X) (A : H Q) :
    HasDerivAt (fun t ↦ (path s h A t).val) (motion s X A.val) 0 := by
  cases s
  · exact h.tangent.mul_const A.val
  exact h.tangent.const_mul A.val

theorem derivative (s : Bool) (h : Real Q X) (A : H Q) (hp : Extends f P) :
    HasDerivAt (fun t ↦ f (path s h A t)) (δ s X P A.val) 0 := by
  have ht := ((((hp.smooth.differentiable (by simp) _).hasFDerivAt).restrictScalars ℝ)
    ).comp_hasDerivAt 0 (tangent s h A)
  simp only [path_zero] at ht
  simp only [← hp.eqn]
  exact ht

end BMSZ.Theory.SiegelInfinitesimal
