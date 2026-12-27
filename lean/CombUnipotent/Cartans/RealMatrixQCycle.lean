import CombUnipotent.Cartans.RealMatrixQPolar

/-! # The even permutation and the unit multiplier in the preferred quaternionic list -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.QuaternionOrientation
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Lines Sum Standard
open Orbit.Orientation (top gram anti flag_unit)
variable {n : ℕ}

variable {t k : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H : Subgroup (V ≃ₗ[ℂ] V)} (p : Standard.Position C H (Chart.quatOrth t k))

/-- On a four-line block this fixes the first slot and cycles the other three. -/
def cycle : Y t k → Y t k
  | (inl (j,b),u) => (inl (j,b ^^ u),b)
  | (inr z,u) => (inr z,u)

theorem cycle_cube (x : Y t k) : cycle (cycle (cycle x)) = x := by
  rcases x with ⟨⟨j,_|_⟩|z,_|_⟩ <;> rfl

def rotate (t k : ℕ) : Perm (Y t k) :=
  ⟨cycle,cycle ∘ cycle,cycle_cube,cycle_cube⟩

theorem rotate_sign (t k : ℕ) : Perm.sign (rotate t k) = 1 := by
  have h : rotate t k * rotate t k * rotate t k = 1 := Equiv.ext cycle_cube
  have h' := congrArg Perm.sign h
  rwa [map_mul,map_mul,Int.units_mul_self,one_mul,map_one] at h'

def multiplier : Y t k → ℂ
  | (_,false) => Complex.I
  | (inl (_,b),true) => if b then -1 else 1
  | (inr _,true) => -Complex.I

theorem multiplier_prod (t k : ℕ) : (∏ u : Y t k, multiplier u) = 1 := by
  rw [Fintype.prod_prod_type,Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp [multiplier,Complex.I_mul_I]

end BMSZ.Counting.RealMatrix.QuaternionOrientation
