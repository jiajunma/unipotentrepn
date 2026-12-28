import CombUnipotent.Theory.GoodIntegralOscillatorCompactCoordinate

/-! # The mixed term in the quadratic commutator -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Compact.Casimir
open Pf

variable {n : ℕ}

variable (a : ℤ) (u v : Point (Fin n)) (p : Poly (Slot (Fin n)))

theorem contraction :
    mixed a (entry u v) p =
      (∑ r, entry r v * act a u r p) + ∑ r, entry u r * act a v r p := by
  simp only [mixed,variation_entry,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem remove_shift (f : Point (Fin n) → Poly (Slot (Fin n))) :
    (∑ r, f r * act a u r p) =
      (∑ r, f r * field (row u r) p) - ((a:ℂ) + n) • (f u * p) := by
  have he (r) : f r * act a u r p = f r * field (row u r) p -
      (if u = r then ((a:ℂ) + n) • (f r * p) else 0) := by
    rw [act]
    split
    · rw [mul_sub,mul_smul_comm]
    rw [sub_zero]
  simp only [he,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem mixed_entry :
    mixed a (entry u v) p =
      ((∑ r, entry r v * field (row u r) p) + ∑ r, entry u r * field (row v r) p) -
        (2 * ((a:ℂ) + n)) • (entry u v * p) := by
  rw [contraction,remove_shift,remove_shift,sub_add_sub_comm,← add_smul,← two_mul]

end Skew.Compact.Casimir
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
