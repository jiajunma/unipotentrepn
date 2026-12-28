import CombUnipotent.Theory.GoodIntegralOscillatorPfLeading

/-! # The diagonal coefficient supplies a canonical normalization -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Pf
open Equiv Equiv.Perm

variable {j n : ℕ}

theorem has_coefficient (h : j ≤ n) : (minor n j).coeff (exponent n j) ≠ 0 := by
  obtain ⟨m,hm⟩ := lead Pivot (ne h)
  have hv := (laws h).highest (lower j)
  have hp := pure hv hm
  have he : m = exponent n j := by
    ext x
    rw [exponent_apply]
    by_cases hx : Pivot x
    · have e : x = diagonal x.1.1 :=
        Prod.ext (Prod.ext rfl hx.2.1) (Prod.ext hx.1.symm hx.2.2)
      have hχ := degree_eq hm.1 (hv.weight (x.1.1,false))
      rw [read_degree hp] at hχ
      simp only [hx,true_and]
      exact (congrArg m e).trans (Nat.cast_injective (R := ℂ) (by
        rw [apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero]
        exact hχ))
    rw [hp x hx,ite_eq_right (fun h ↦ hx h.1)]
  rw [← he]
  exact hm.1

def principalPfaffian (n j : ℕ) :=
  ((minor n j).coeff (exponent n j))⁻¹ • minor n j

theorem coefficient (h : j ≤ n) :
    (principalPfaffian n j).coeff (exponent n j) = 1 := by
  rw [principalPfaffian,smul_eq_C_mul,coeff_C_mul,inv_mul_cancel₀ (has_coefficient h)]

theorem present (h : j ≤ n) : principalPfaffian n j ≠ 0 := by
  intro he
  have hv := coefficient h
  rw [he] at hv
  exact zero_ne_one hv

end Skew.Pf
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
