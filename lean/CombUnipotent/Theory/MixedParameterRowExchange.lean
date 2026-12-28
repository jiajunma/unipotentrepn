import CombUnipotent.Theory.MixedParameterRowDilation

/-! # The modular character takes the same value on each coordinate dilation -/

noncomputable section
namespace BMSZ.Theory.MixedParameter.Segment
open MeasureTheory Matrix
open GoodUnitary (Slots)
open scoped Classical Matrix NNReal

namespace Reduction
variable {ι : Type} [DecidableEq ι] [Fintype ι] {R : Type} [DivisionRing R] [Algebra ℝ R]

def exchange (i j : ι) (R : Type) [DivisionRing R] : Matrix ι ι R :=
  Matrix.of fun a b ↦ if Equiv.swap i j a = b then 1 else 0

omit [Algebra ℝ R] [Fintype ι] in
theorem exchange_entry (i j a b : ι) : exchange i j R a b =
    if Equiv.swap i j a = b then 1 else 0 := rfl

omit [Algebra ℝ R] in
theorem square_exchange (i j : ι) : exchange i j R * exchange i j R = 1 := by
  ext a b
  rw [Matrix.mul_apply,Finset.sum_eq_single (Equiv.swap i j a)]
  · simp [exchange_entry,Matrix.one_apply]
  · intro l _ hl
    rw [exchange_entry,ite_eq_right (Ne.symm hl),zero_mul]
  · simp

def swapUnit (R : Type) [DivisionRing R] (i j : ι) : GL ι R :=
  ⟨exchange i j R,exchange i j R,square_exchange i j,square_exchange i j⟩

theorem swap_dilation (i j : ι) (r : ℝˣ) :
    swapUnit R i j * dilation R j r = dilation R i r * swapUnit R i j := by
  apply Units.ext
  change exchange i j R * (dilation R j r).val =
    (dilation R i r).val * exchange i j R
  rw [dilation_val,dilation_val]
  ext a b
  rw [mul_diagonal,diagonal_mul,exchange_entry]
  by_cases h : Equiv.swap i j a = b
  · subst b
    have e : Equiv.swap i j a = j ↔ a = i := by
      have t := (Equiv.swap i j).injective.eq_iff (a := a) (b := i)
      rwa [Equiv.swap_apply_left] at t
    simp [e]
  simp [h]

variable (φ : GL ι R →* ℝ≥0)

theorem dilation_equal (i j : ι) (r : ℝˣ) :
    φ (dilation R j r) = φ (dilation R i r) := by
  have e := congrArg φ (swap_dilation (R := R) i j r)
  rw [map_mul,map_mul,mul_comm (φ (dilation R i r))] at e
  exact mul_left_cancel₀ (show φ (swapUnit R i j) ≠ 0 from
    left_ne_zero_of_mul_eq_one (by rw [← map_mul,mul_inv_cancel,map_one])) e

end Reduction
end BMSZ.Theory.MixedParameter.Segment
