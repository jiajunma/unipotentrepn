import CombUnipotent.Theory.GoodIntegralOscillatorPfProduct

/-! # Commuting a coordinate derivative past a simultaneous row and column field -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Pf
open Equiv Equiv.Perm

variable {ι : Type} [Fintype ι]

theorem variation_field {p : Entries ι} (a b r t : ι) :
    pderiv (a,b) (field (row r t) p) =
      field (row r t) (pderiv (a,b) p) +
        ((if r = a then pderiv (t,b) p else 0) +
          (if r = b then pderiv (a,t) p else 0)) := by
  simp only [field_row,map_add,map_sum,pderiv_mul,pderiv_comm (a,b),pderiv_X,Pi.single_apply,
    Prod.mk.injEq,mul_ite,mul_one,mul_zero,Finset.sum_add_distrib]
  rw [add_add_add_comm]
  simp [ite_and,Finset.sum_ite_irrel]

omit [Fintype ι] in
theorem skew_partial {p : Entries ι} (h : Alternating p) (x : ι × ι) :
    Alternating (pderiv x p) := by
  intro i j
  rw [pderiv_comm _ x,pderiv_comm _ x,← map_add,h i j,map_zero]

end Skew.Pf
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
