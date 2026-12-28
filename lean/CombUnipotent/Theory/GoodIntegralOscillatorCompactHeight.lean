import CombUnipotent.Theory.GoodIntegralOscillatorCompactSelect

/-! # A lower bound on index sums forces the highest weight equations -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer
namespace Skew.Compact

variable {n : ℕ}

variable {U : Submodule ℂ (Poly (Slot (Fin n)))} {p : Poly (Slot (Fin n))} {m : Exponents (Fin n)}

def height (m : Exponents (Fin n)) := ∑ i : Point (Fin n), i.1.val * degree m i

theorem height_add (m d : Exponents (Fin n)) : height (m+d) = height m + height d := by
  rw [height,height,height,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [degree,add_apply,Finset.sum_add_distrib]
  rw [add_add_add_comm,mul_add]

theorem height_single (i j : Point (Fin n)) :
    height (Finsupp.single (i,j) 1) = i.1.val + j.1.val := by
  simp [height,degree,Finsupp.single_apply,ite_and,Finset.sum_ite_irrel,mul_add,
    mul_ite,Finset.sum_add_distrib]

theorem JointWeight.height_eq (h : JointWeight p m) {d : Exponents (Fin n)}
    (hd : p.coeff d ≠ 0) : height d = height m := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_injective (R := ℂ) (degree_eq hd (h i))]

theorem JointWeight.descent (h : JointWeight p m) {i j : Slot (Fin n)}
    (hi : i.1.1.val + i.2.1.val < j.1.1.val + j.2.1.val)
    {d : Exponents (Fin n)} (hd : (pderiv j p * X i).coeff d ≠ 0) :
    height d < height m := by
  have hn : d i ≠ 0 := by
    by_contra hh
    apply hd
    simp [coeff_mul_X',hh,Finsupp.mem_support_iff]
  obtain ⟨r,rfl⟩ := Skew.cut hn
  rw [coeff_mul_X,detected] at hd
  rw [← h.height_eq hd,height_add,height_add,height_single,height_single]
  omega

end Skew.Compact
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
