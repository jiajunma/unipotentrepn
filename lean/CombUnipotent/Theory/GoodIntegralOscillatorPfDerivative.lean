import CombUnipotent.Theory.GoodIntegralOscillatorPfWeight

/-! # The principal derivative identity and the strict adjacent Fischer test -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Pf
open Equiv Equiv.Perm

variable {n : ℕ} (i : Fin n)

theorem derivative :
    pderiv (diagonal i) (principalPfaffian n (i.val+1)) = principalPfaffian n i.val := by
  have h := previous i (normalized (n := n) (j := i.val+1) i.isLt)
  obtain ⟨c,hc⟩ := unique ((normalized i.isLt.le).highest (lower i.val)) h (present i.isLt.le)
  have ht := congrArg (fun p : Poly (Slot (Fin n)) ↦ p.coeff (exponent n i.val)) hc
  change (pderiv (diagonal i) (principalPfaffian n (i.val+1))).coeff (exponent n i.val) =
    (c • principalPfaffian n i.val).coeff (exponent n i.val) at ht
  rw [coeff_pderiv,← next,coefficient i.isLt,last_zero,Nat.cast_zero,zero_add,mul_one,
    smul_eq_C_mul,coeff_C_mul,coefficient i.isLt.le,mul_one] at ht
  rw [hc,← ht,one_smul]

theorem strictly_positive {p : Poly (Slot (Fin n))} (hp : Flag (principalPfaffian n) n p) :
    0 < (pairing (pderiv (diagonal i) (principalPfaffian n (i.val+1) * p))
      (principalPfaffian n i.val * p)).re :=
  (minors n).positive i (derivative i) hp

theorem nonvanishing {p : Poly (Slot (Fin n))} (hp : Flag (principalPfaffian n) n p) :
    pairing (pderiv (diagonal i) (principalPfaffian n (i.val+1) * p))
      (principalPfaffian n i.val * p) ≠ 0 := by
  intro h
  have he := strictly_positive i hp
  rw [h,Complex.zero_re] at he
  exact lt_irrefl _ he

end Skew.Pf
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
