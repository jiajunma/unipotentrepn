import CombUnipotent.Cartans.RealParameterBChamber

/-! # The doubled imaginary shift from the compact and noncompact root signs -/

noncomputable section

namespace BMSZ.Counting.CartanB.Langlands.Chamber
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum
variable {t s r n : ℕ} {A : Type}

abbrev Plane (s r : ℕ) := Fin s ⊕ Fin r
def plane (k : Plane s r) : Axis t s r A := inr (inl k)
def planes (g : N t s r A) : Perm (Plane s r) := Equiv.sumCongr g.1.2.π g.2.π

theorem plane_image (g : N t s r A) (k : Plane s r) :
    (realIncl g).π (plane k) = plane (planes g k) := rfl

theorem planes_right (g : N t s r A) (k : Plane s r) :
    (planes g k).isRight = k.isRight := by cases k <;> rfl

variable (o : Axis t s r A ≃ Fin n) (q : SignedPerm (Axis t s r A))

/-- The compact sum contains long roots on equal-sign planes and short
roots on planes of the sign of the unpaired real axis. -/
def compact (positive : Bool) (k : Plane s r) : ℤ :=
  (if k.isRight = positive then (unitSign q (plane k)).val else 0) +
    ∑ j : Plane s r, if k.isRight = j.isRight then two o q (plane k) (plane j) else 0

def roots (o : Axis t s r A ≃ Fin n) (positive : Bool) : ChoiceOfRoots t s r A :=
  fun f ↦
    { pair := paired o f
      short := fun k ↦ unitSign f (plane k)
      plus := fun k j ↦ direction o f true (plane k) (plane j)
      minus := fun k j ↦ direction o f false (plane k) (plane j)
      compactPair := fun _ ↦ 0
      compact := compact o f positive }

theorem compact_left (g : N t s r A) (positive : Bool) (k : Plane s r) :
    compact o (realIncl g * q) positive (planes g k) =
      (unitSign (realIncl g) ((realIncl g).π (plane k))).val * compact o q positive k := by
  rw [compact,compact,← Equiv.sum_comp (planes g),mul_add,mul_sum]
  congr 1
  · rw [planes_right,← plane_image,product_sign,Units.val_mul]
    split <;> simp
  · apply sum_congr rfl
    intro j _
    rw [planes_right,planes_right,← plane_image,← plane_image,two_left]
    split <;> simp

theorem doubled (positive : Bool) (k : Plane s r) :
    (roots o positive q).twiceDelta (A := A) (plane k) =
      (unitSign q (plane k)).val + (∑ j : Plane s r, two o q (plane k) (plane j)) -
        2 * compact o q positive k := by
  have he : two o q (plane k) (plane k) = 0 := by simp [two_eq,before]
  rw [← sum_erase_add _ (fun j : Plane s r ↦ two o q (plane k) (plane j)) (mem_univ k),
    he,add_zero]
  simp [roots,Directions.twiceDelta,plane,two]

theorem doubled_left (g : N t s r A) (positive : Bool) (k : Plane s r) :
    (roots o positive (realIncl g * q)).twiceDelta (A := A) (plane (planes g k)) =
      (unitSign (realIncl g) ((realIncl g).π (plane k))).val *
        (roots o positive q).twiceDelta (A := A) (plane k) := by
  rw [doubled,doubled,compact_left,← Equiv.sum_comp (planes g)]
  simp only [← plane_image,two_left,product_sign,Units.val_mul,← mul_sum]
  ring

theorem covariant (positive : Bool) : Covariant (roots o positive) := by
  intro g f
  funext j
  obtain ⟨i,rfl⟩ := (realIncl g).π.surjective j
  rw [lattice_apply]
  rcases i with x|(k|a)
  · have hh := congrArg Units.val (paired_left o f g x)
    rw [Units.val_mul] at hh
    change (paired o (realIncl g*f) _).val - 2*0 =
      _ * ((paired o f x.1).val - 2*0)
    simpa using hh
  · exact doubled_left o f g positive k
  · exact (mul_zero _).symm

end BMSZ.Counting.CartanB.Langlands.Chamber
