import CombUnipotent.Theory.GoodIntegralOscillatorPfPrincipal

/-! # The diagonal monomial in every principal Pfaffian -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Pf
open Equiv Equiv.Perm

variable {j n : ℕ}

def exponent (n j : ℕ) : Exponents (Fin n) :=
  Finsupp.equivFunOnFinite.symm (fun x ↦ if Pivot x ∧ head j x.1.1 then 1 else 0)

theorem exponent_apply (x : Slot (Fin n)) :
    exponent n j x = if Pivot x ∧ head j x.1.1 then 1 else 0 := rfl

theorem last_zero (i : Fin n) : exponent n i.val (diagonal i) = 0 := by
  simp [exponent_apply,head]

theorem next (i : Fin n) :
    exponent n (i.val + 1) = exponent n i.val + Finsupp.single (diagonal i) 1 := by
  ext x
  rw [add_apply,exponent_apply,exponent_apply]
  by_cases h : x = diagonal i
  · subst x
    simp [Pivot,head]
  rw [Finsupp.single_eq_of_ne h,add_zero]
  by_cases hx : Pivot x
  · have he : x.1.1.val ≠ i.val := by
      intro e
      apply h
      have ht := Fin.ext e
      exact Prod.ext (Prod.ext ht hx.2.1) (Prod.ext (hx.1.symm.trans ht) hx.2.2)
    have hv : head (i.val + 1) x.1.1 ↔ head i.val x.1.1 :=
      Nat.lt_succ_iff.trans (le_iff_lt_or_eq.trans (or_iff_left he))
    rw [hv]
  simp [hx]

end Skew.Pf
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
