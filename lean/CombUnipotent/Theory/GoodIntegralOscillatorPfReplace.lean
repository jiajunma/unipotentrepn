import CombUnipotent.Theory.GoodIntegralOscillatorPfProduct

/-! # An elementary row field replaces a single label -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Pf
open Equiv Equiv.Perm

variable {ι α : Type} [Fintype ι] [Fintype α]

theorem at_variable (r t a b : ι) :
    field (row r t) (X (a,b) : Entries ι) =
      (if a = t then X (r,b) else 0) + (if b = t then X (a,r) else 0) := by
  rw [field_row]
  simp only [pderiv_X,Pi.single_apply,Prod.mk.injEq,ite_mul,one_mul,zero_mul]
  by_cases ha : a = t <;> by_cases hb : b = t <;> simp [ha,hb]

def replace (r t u : ι) := if u = t then r else u

theorem at_pair (r t a b : ι) (hn : a ≠ b) :
    field (row r t) (X (a,b) : Entries ι) =
      if a = t ∨ b = t then X (replace r t a,replace r t b) else 0 := by
  rw [at_variable]
  by_cases ha : a = t
  · subst t
    simp [replace,hn.symm]
  by_cases hb : b = t <;> simp [replace,ha,hb]

end Skew.Pf
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
