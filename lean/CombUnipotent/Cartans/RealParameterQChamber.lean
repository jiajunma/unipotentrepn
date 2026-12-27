import CombUnipotent.Cartans.RealParameterQConjugacy
import CombUnipotent.Cartans.RealMatrixSpDelta

/-! # Positive imaginary roots in types C* and D* -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open CartanB RealTorus Sum
variable {t s r : ℕ} {B G : Type}
open CartanB.Langlands (N lattice_apply product_sign)
open CartanB.Langlands.Chamber (Plane plane planes plane_image planes_right direction paired
  paired_left before_product two two_left two_eq before)
namespace Chamber
variable {n : ℕ} (o : I t s r ≃ Fin n) (q : SignedPerm (I t s r))

def compactC (i : Plane s r) : ℤ :=
  2 * (unitSign q (plane i)).val +
    ∑ j ∈ univ.erase i, if i.isRight = j.isRight then two o q (plane i) (plane j) else 0

def roots (axial : Bool) (o : I t s r ≃ Fin n) : Roots t s r :=
  fun f ↦
    { pair := paired o f
      short := fun k ↦ unitSign f (plane k)
      plus := fun k j ↦ direction o f true (plane k) (plane j)
      minus := fun k j ↦ direction o f false (plane k) (plane j)
      compactPair := fun j ↦ (paired o f j).val
      compact := fun i ↦ if axial then compactC o f i else
        ∑ j ∈ univ.erase i, (direction o f false (plane i) (plane j)).val }

theorem doubled_C (i : Plane s r) :
    delta true (roots true o q) (plane i) =
      2 * (unitSign q (plane i)).val +
        (∑ j ∈ univ.erase i, two o q (plane i) (plane j)) - 2 * compactC o q i := by
  simp only [roots,delta,Directions.twiceDelta,plane,two,↓reduceIte,sum_erase_eq_sub (mem_univ _)]
  ring

theorem compact_C_left (g : N t s r (Fin 0)) (i : Plane s r) :
    compactC o (realIncl g * q) (planes g i) =
      (unitSign (realIncl g) ((realIncl g).π (plane i))).val * compactC o q i := by
  rw [compactC,compactC,sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub (mem_univ _),
    ← Equiv.sum_comp (planes g),mul_add,mul_sub,mul_sum]
  congr 1
  · rw [← plane_image,product_sign,Units.val_mul]
    ring
  congr 1
  · apply sum_congr rfl
    intro j _
    rw [planes_right,planes_right,← plane_image,← plane_image,two_left]
    split <;> simp
  · simp only [← plane_image,two_left,↓reduceIte]

theorem doubled_C_left (g : N t s r (Fin 0)) (i : Plane s r) :
    delta true (roots true o (realIncl g * q)) (plane (planes g i)) =
      (unitSign (realIncl g) ((realIncl g).π (plane i))).val *
        delta true (roots true o q) (plane i) := by
  rw [doubled_C,doubled_C,compact_C_left,sum_erase_eq_sub (mem_univ _),
    sum_erase_eq_sub (mem_univ _),← Equiv.sum_comp (planes g)]
  simp only [← plane_image,two_left,product_sign,Units.val_mul,← mul_sum]
  ring

end Chamber

end BMSZ.Counting.CartanQ.Langlands
