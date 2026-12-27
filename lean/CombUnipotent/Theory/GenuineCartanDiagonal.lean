import CombUnipotent.Theory.GenuineCartanNormalizer
import CombUnipotent.Theory.FinePhase

/-! # The actual diagonal split torus in symplectic Witt coordinates -/

noncomputable section

namespace BMSZ.Theory.GenuineCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open scoped Classical

open ClassicalSpace (Coord symplectic)
open scoped ComplexConjugate
variable {n : ℕ}

abbrev Plane (n : ℕ) := Coord n × Coord n

def scale (a : Torus n) (x : Plane n) : Plane n :=
  (fun i ↦ (a i).val * x.1 i,fun i ↦ ((a i).val)⁻¹ * x.2 i)

theorem scale_mul (a b : Torus n) (x : Plane n) :
    scale (a*b) x = scale a (scale b x) := by
  ext i <;> simp [scale,mul_assoc,mul_left_comm]

theorem scale_one (x : Plane n) : scale 1 x = x := by
  ext i <;> simp [scale]

def linear (a : Torus n) : Plane n ≃ₗ[ℂ] Plane n where
  toFun := scale a
  invFun := scale a⁻¹
  left_inv x := by rw [← scale_mul,inv_mul_cancel,scale_one]
  right_inv x := by rw [← scale_mul,mul_inv_cancel,scale_one]
  map_add' x y := by ext i <;> simp [scale,mul_add]
  map_smul' c x := by ext i <;> simp [scale,mul_left_comm]

theorem scale_form (a : Torus n) (x y : Plane n) :
    (symplectic n).B (scale a x) (scale a y) = (symplectic n).B x y := by
  change (scale a x).1 ⬝ᵥ (scale a y).2 - (scale a x).2 ⬝ᵥ (scale a y).1 =
    x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1
  simp only [dotProduct,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hn : ((a i).val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (a i).ne_zero
  simp only [scale,Complex.ofReal_inv]
  field_simp

def axis (n : ℕ) : Torus n →* (symplectic n).realGroup where
  toFun a := ⟨linear a,scale_form a,by
    intro x
    change star (scale a x) = scale a (star x)
    ext i <;> simp [scale]⟩
  map_one' := Subtype.ext (LinearEquiv.ext scale_one)
  map_mul' a b := Subtype.ext (LinearEquiv.ext (scale_mul a b))

theorem compact_sign (a : Torus n) (ha : a^2 = 1) :
    (axis n a).val ∈ (symplectic n).compactGroup := by
  refine ⟨(axis n a).property,?_⟩
  intro x
  change ((scale a x).2,-(scale a x).1) = scale a (x.2,-x.1)
  have hi : a⁻¹ = a := inv_eq_of_mul_eq_one_right (pow_two a ▸ ha)
  have he (i : Fin n) : (a i).val⁻¹ = (a i).val := by
    rw [← Units.val_inv_eq_inv_val]
    exact congrArg Units.val (congrFun hi i)
  ext i <;> simp [scale,he]

theorem injective_axis : Function.Injective (axis n) := by
  intro a b h
  have he : scale a (1,0) = scale b (1,0) := congrArg (fun v ↦ v.val ((1 : Coord n),0)) h
  funext i
  apply Units.ext
  apply Complex.ofReal_injective
  simpa [scale] using congrArg (fun v ↦ v.1 i) he

end BMSZ.Theory.GenuineCartan
