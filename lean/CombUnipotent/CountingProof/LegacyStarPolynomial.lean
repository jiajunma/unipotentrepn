import CombUnipotent.CountingProof.LegacyStar
import Mathlib.Algebra.MvPolynomial.Eval

/-! # The two integer indeterminates and the specialization of countDS -/

noncomputable section
namespace BMSZ.Counting.LegacyStar
open DualPart Orbit Quaternionic MvPolynomial

variable {xs : DualPart}

abbrev RingPQ := MvPolynomial Bool ℤ

/-- Variables false and true represent p and q in this order. -/
def polynomial (xs : DualPart) : Option RingPQ := countCS (X false) (X true) xs

def exponent (z : Signs) : Bool →₀ ℕ :=
  Finsupp.single false z.1 + Finsupp.single true z.2

def coefficient (xs : DualPart) (z : Signs) : Option ℤ :=
  (polynomial xs).map fun f ↦ f.coeff (exponent z)

theorem exponent_inj : Function.Injective exponent := by
  intro x y he
  have ha := DFunLike.congr_fun he false
  have hb := DFunLike.congr_fun he true
  exact Prod.ext (by simpa [exponent] using ha) (by simpa [exponent] using hb)

theorem term_coeff (c i j : ℕ) (z : Signs) :
    (c • ((X false : RingPQ)^i * X true ^ j)).coeff (exponent z) =
      if (i,j) = z then (c : ℤ) else 0 := by
  rw [AddMonoidAlgebra.coeff_smul,smul_apply,X_pow_eq_monomial,X_pow_eq_monomial,monomial_mul_monomial,
    coeff_monomial]
  change c • (if exponent z = exponent (i,j) then (1:ℤ)*1 else 0) = _
  simp only [exponent_inj.eq_iff,show z = (i,j) ↔ (i,j) = z from eq_comm]
  split <;> simp

/-- The entire bivariate integer polynomial, including off-diagonal
coefficients and both orders of the signature. -/
theorem coefficient_eq (h : OrbitInput xs .C) (z : Signs) :
    coefficient xs z = some (countC xs z : ℤ) := by
  rw [coefficient,polynomial,countCS_eq h,Option.map_some,coeff_sum]
  simp only [term_coeff]
  have hp : 0 < xs.sum := by
    have hg := (checks_C h.sorted).mpr h
    simp only [checks,Bool.and_eq_true,beq_iff_eq] at hg
    omega
  by_cases hz : z.1 + z.2 = xs.sum-1
  · let i : Fin xs.sum := ⟨z.1,by omega⟩
    have he : (i.val,xs.sum-1-i.val) = z := Prod.ext rfl (by dsimp [i]; omega)
    rw [Finset.sum_eq_single i]
    · rw [he,ite_eq_left rfl]
    · intro j _ hji
      exact ite_eq_right fun e ↦ hji (Fin.ext (congrArg Prod.fst e))
    · simp
  · have he : countC xs z = 0 := by
      apply Nat.eq_zero_of_not_pos
      exact fun hv ↦ hz ((countC_positive_iff h z).mp hv).2.1
    rw [he,Nat.cast_zero,Finset.sum_eq_zero]
    intro i _
    apply ite_eq_right
    rw [Prod.ext_iff]
    omega

theorem coefficient_positive (h : OrbitInput xs .C) (z : Signs) :
    (∃ c : ℤ, coefficient xs z = some c ∧ 0 < c) ↔
    DualPart.Quasi xs .C ∧ z.1 + z.2 = xs.sum-1 ∧ bothEven z ∧ lowerC xs ≤ min z.1 z.2 := by
  rw [coefficient_eq h]
  refine Iff.trans ?_ (countC_positive_iff h z)
  simp only [Option.some.injEq]
  constructor
  · rintro ⟨_,rfl,hc⟩
    exact Int.natCast_pos.mp hc
  · intro hc
    exact ⟨_,rfl,Int.natCast_pos.mpr hc⟩

theorem evaluation (h : OrbitInput xs .C) :
    (polynomial xs).map (MvPolynomial.eval (fun _ ↦ (1 : ℤ))) =
      some (rowProduct xs : ℤ) := by
  rw [polynomial,countCS_eq h,Option.map_some,← sum_countC h]
  simp [map_sum]

/-- The literal specialization of the polynomial after deleting one row. -/
def dsEvaluation (xs : DualPart) : Option ℤ :=
  if checks xs 0 then
    (polynomial xs.tail).map (MvPolynomial.eval (fun _ ↦ (1 : ℤ))) else none

theorem dsEvaluation_eq (h : OrbitInput xs .D) :
    dsEvaluation xs = (countDS xs).map Nat.cast := by
  rw [dsEvaluation,countDS,ite_eq_left ((checks_D h.sorted).mpr h),
    ite_eq_left ((checks_D h.sorted).mpr h)]
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [List.tail_cons,evaluation (xs := xs) h.tail,countCS_one (xs := xs) h.tail]
    rfl

end BMSZ.Counting.LegacyStar
