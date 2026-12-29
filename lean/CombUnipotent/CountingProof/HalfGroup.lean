import CombUnipotent.CountingProof.FrameCocycle
import Mathlib.Algebra.Group.MinimalAxioms

/-! # The group law over a subgroup of the signed unitary group

The coordinate over g squares to the determinant of its upper left
block. The normalized multiplier corrects multiplication on this
coordinate. Restriction to a subgroup does not change the two sheets.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {s : GroupLabel}

structure Half (S : Subgroup (group s)) where
  point : S
  value : ℂ
  square : value ^ 2 = base point.val

variable {S : Subgroup (group s)}

theorem half_ext {x y : Half S} (hp : x.point = y.point) (hz : x.value = y.value) : x = y := by
  cases x
  cases y
  simp_all

theorem value_ne (x : Half S) : x.value ≠ 0 := by
  intro hz
  apply base_ne x.point.val
  rw [← x.square, hz, zero_pow (by decide : 2 ≠ 0)]

theorem base_one (s : GroupLabel) : base (1 : group s) = 1 := factor_one _

instance halfOne : One (Half S) where
  one := ⟨1, 1, by rw [one_pow, Subgroup.coe_one, base_one]⟩

instance halfMul : Mul (Half S) where
  mul x y := ⟨x.point * y.point, x.value * y.value * multiplier x.point.val y.point.val, by
    rw [mul_pow, mul_pow, x.square, y.square, Subgroup.coe_mul, base_mul]⟩

instance halfInv : Inv (Half S) where
  inv x := ⟨x.point⁻¹, (x.value * multiplier x.point.val⁻¹ x.point.val)⁻¹, by
    rw [inv_pow, mul_pow, x.square, Subgroup.coe_inv]
    apply inv_eq_of_mul_eq_one_left
    rw [← mul_assoc, ← base_mul, inv_mul_cancel, base_one]⟩

theorem half_assoc (x y z : Half S) : x * y * z = x * (y * z) := by
  apply half_ext (mul_assoc x.point y.point z.point)
  change x.value * y.value * multiplier x.point.val y.point.val * z.value *
    multiplier (x.point.val * y.point.val) z.point.val =
    x.value * (y.value * z.value * multiplier y.point.val z.point.val) *
    multiplier x.point.val (y.point.val * z.point.val)
  linear_combination x.value * y.value * z.value *
    multiplier_identity x.point.val y.point.val z.point.val

theorem half_one_mul (x : Half S) : 1 * x = x := by
  apply half_ext (one_mul x.point)
  change 1 * x.value * multiplier 1 x.point.val = x.value
  rw [one_mul, one_multiplier, mul_one]

theorem half_inv_mul (x : Half S) : x⁻¹ * x = 1 := by
  apply half_ext (inv_mul_cancel x.point)
  let c := multiplier x.point.val⁻¹ x.point.val
  change (x.value * c)⁻¹ * x.value * c = 1
  rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero (value_ne x) (multiplier_ne _ _))]

instance halfGroup : Group (Half S) :=
  Group.ofLeftAxioms half_assoc half_one_mul half_inv_mul

def project (S : Subgroup (group s)) : Half S →* S where
  toFun := Half.point
  map_one' := rfl
  map_mul' _ _ := rfl

theorem value_mul (x y : Half S) :
    (x*y).value = x.value * y.value * multiplier (project S x).val (project S y).val := rfl

theorem project_onto (S : Subgroup (group s)) : Function.Surjective (project S) := by
  intro g
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (base g.val) (n := 2) (by decide)
  exact ⟨⟨g, z, hz⟩, rfl⟩

end BMSZ.Counting.Metaplectic
