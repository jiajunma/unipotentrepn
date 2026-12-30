import CombUnipotent.LeviExtension.LiftGrading
import CombUnipotent.LeviExtension.ColumnExtraction

/-! # Coefficients along the inducing line of a graded compact family -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open Columns Module

variable {Y X : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup X] [Module ℂ X]
    (F : ℕ → End ℂ Y) (a : Y →ₗ[ℂ] X)

/-- The total homogeneous component is evaluated at $(1,0)$. Its degree
is retained as the exponent of the remaining parameter. -/
def inducingCoefficients : Y →ₗ[ℂ] (ℤ → X) :=
  LinearMap.pi fun i ↦ if 0 ≤ i then a.comp (F i.toNat) else 0

theorem inducing_nat (x : Y) (n : ℕ) :
    inducingCoefficients F a x n = a (F n x) := by
  simp only [inducingCoefficients, LinearMap.pi_apply, Int.natCast_nonneg, ite_true,
    Int.toNat_natCast, LinearMap.comp_apply]

theorem inducing_neg (x : Y) {n : ℤ} (h : n < 0) :
    inducingCoefficients F a x n = 0 := by
  simp only [inducingCoefficients, LinearMap.pi_apply, not_le.mpr h, ite_false,
    LinearMap.zero_apply]

/-- A degree one operator shifts the Laurent exponent by one. -/
theorem inducing_shift {D : Y → Y} (hd : Raises F D) {u : X → X} (hu : u 0 = 0)
    (h : ∀ y, a (D y) = u (a y)) (y : Y) (i : ℤ) :
    inducingCoefficients F a (D y) i = u (inducingCoefficients F a y (i-1)) := by
  by_cases hi : i < 0
  · rw [inducing_neg F a _ hi, inducing_neg F a _ (show i-1 < 0 by omega), hu]
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hi)
  rw [inducing_nat]
  cases n with
  | zero =>
    rw [hd.1,map_zero,inducing_neg F a _ (show (↑(0 : ℕ) : ℤ)-1 < 0 by decide),hu]
  | succ n =>
    rw [hd.2,h,show (↑(n+1) : ℤ)-1 = n by omega,inducing_nat]

theorem inducing_preserve {D : Y → Y} (hd : ∀ i y, F i (D y) = D (F i y))
    {u : X → X} (hu : u 0 = 0) (h : ∀ y, a (D y) = u (a y)) (y : Y) (i : ℤ) :
    inducingCoefficients F a (D y) i = u (inducingCoefficients F a y i) := by
  by_cases hi : i < 0
  · rw [inducing_neg F a _ hi,inducing_neg F a _ hi,hu]
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hi)
  rw [inducing_nat,hd,h,inducing_nat]

end BMSZ.Theory.LeviExtension.CompactLift
