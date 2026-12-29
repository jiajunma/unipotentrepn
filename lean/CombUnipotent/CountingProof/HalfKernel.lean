import CombUnipotent.CountingProof.HalfGroup
import CombUnipotent.CountingProof.UnitaryCoverings

/-! # The central sign in the determinant cover

Every fibre consists of a pair of distinct points. The two points
over the identity commute with the entire covering group.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {s : GroupLabel}

variable {S : Subgroup (group s)}

def centralSign (S : Subgroup (group s)) : Half S :=
  ⟨1, -1, by rw [Subgroup.coe_one, base_one]; norm_num⟩

theorem sign_ne (S : Subgroup (group s)) : centralSign S ≠ 1 := by
  intro h
  have eq : (-1 : ℂ) = 1 := congrArg Half.value h
  norm_num at eq

theorem sign_value (x : Half S) : (centralSign S * x).value = -x.value := by
  change -1 * x.value * multiplier 1 x.point.val = _
  rw [one_multiplier, mul_one, neg_one_mul]

theorem sign_central (x : Half S) : centralSign S * x = x * centralSign S := by
  apply half_ext ((one_mul x.point).trans (mul_one _).symm)
  rw [sign_value]
  change -x.value = x.value * -1 * multiplier x.point.val 1
  rw [multiplier_one, mul_one, mul_neg_one]

theorem sign_square (S : Subgroup (group s)) : centralSign S * centralSign S = 1 := by
  apply half_ext (one_mul _)
  rw [sign_value]
  exact neg_neg (1 : ℂ)

theorem projection_kernel (x : Half S) :
    project S x = 1 ↔ x = 1 ∨ x = centralSign S := by
  constructor
  · intro hx
    change x.point = 1 at hx
    have hz := x.square
    rw [hx, Subgroup.coe_one, base_one, sq_eq_one_iff] at hz
    exact hz.imp (fun e ↦ half_ext hx e) (fun e ↦ half_ext hx e)
  · rintro (rfl | rfl) <;> rfl

theorem projection_fiber (x y : Half S) :
    project S x = project S y ↔ x = y ∨ x = centralSign S * y :=
  fiber_iff projection_kernel x y

theorem sign_free (x : Half S) : centralSign S * x ≠ x := by
  intro h
  exact sign_ne S (mul_right_cancel (h.trans (one_mul x).symm))

theorem project_finite (S : Subgroup (group s)) : ((project S).ker : Set (Half S)).Finite := by
  apply (Set.Finite.insert (1 : Half S) (Set.finite_singleton (centralSign S))).subset
  exact fun x hx ↦ (projection_kernel x).mp hx

end BMSZ.Counting.Metaplectic
