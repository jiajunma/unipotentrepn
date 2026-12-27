import CombUnipotent.Cartans.RealMatrixImaginary

/-! # The doubled type D shift from the actual imaginary root spaces -/

noncomputable section

namespace BMSZ.Counting.CartanD.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum CartanB.Langlands CartanB.Langlands.Chamber
open RealMatrix.Imaginary
open CartanB (realIncl)
variable {t s r n : ℕ} {A : Type} (o : Axis t s r A ≃ Fin n)
  (f : SignedPerm (Axis t s r A))

/-- Each noncompact positive root contributes its coefficient to twice δ.
Each compact one contributes its negative. -/
def factor (k l : Plane s r) : ℤ := if k.isRight = l.isRight then -1 else 1

def planeShift (k : Plane s r) : ℤ :=
  ∑ l : Plane s r, factor k l * two o f (plane k) (plane l)

def delta : Axis t s r A → ℤ
  | inl x => (Chamber.paired o f x.1).val
  | inr (inl k) => planeShift o f k
  | inr (inr _) => 0

theorem plane_even (k : Plane s r) : Even (planeShift o f k) := by
  apply even_sum
  intro l _
  apply Even.mul_left
  rw [two_eq]
  split
  · exact even_two.mul_right _
  · exact Even.zero

theorem plane_left (g : N t s r A) (k : Plane s r) :
    planeShift o (realIncl g * f) (planes g k) =
      (CartanB.unitSign (realIncl g) ((realIncl g).π (plane k))).val * planeShift o f k := by
  rw [planeShift,planeShift,← Equiv.sum_comp (planes g),mul_sum]
  apply sum_congr rfl
  intro l _
  rw [factor,factor,planes_right,planes_right,← plane_image,← plane_image,two_left,mul_left_comm]

theorem delta_left (g : N t s r A) :
    delta o (realIncl g * f) = CartanB.lattice (Equiv.refl _) (realIncl g) (delta o f) := by
  funext j
  obtain ⟨i,rfl⟩ := (realIncl g).π.surjective j
  rw [lattice_apply]
  rcases i with x|(k|a)
  · exact congrArg Units.val (paired_left o f g x)
  · exact plane_left o f g k
  · exact (mul_zero _).symm

variable [DecidableEq A] [Fintype A]

def actionOnRoot (i j : Lines.LinesOf t s r A) : ℤ :=
  let D := RealMatrix.paired t s r A
  if D.root i j ∈ D.space.k then -1 else 1

theorem onPair (j : Fin t) (b : Bool) :
    actionOnRoot (s := s) (r := r) (A := A) (member j false b) (member j true b) = 1 := by
  let D := RealMatrix.paired t s r A
  apply ite_eq_right
  intro h
  have hz := Submodule.disjoint_def.mp D.space.cartan_disjoint _ h (pair_even j b)
  exact D.root_ne (by simp [member]) hz

theorem onPlane (k l : Plane s r) (b c : Bool) (hn : k ≠ l) :
    actionOnRoot (t := t) (A := A) (circle k b) (circle l c) = factor k l := by
  exact if_congr (long_even k l b c hn).1 rfl rfl

theorem plane_formula (k : Plane s r) :
    planeShift o f k = ∑ l ∈ univ.erase k,
      (actionOnRoot (t := t) (A := A) (circle k false) (circle l false) *
          (direction o f true (plane k) (plane l)).val +
        actionOnRoot (t := t) (A := A) (circle k false) (circle l true) *
          (direction o f false (plane k) (plane l)).val) := by
  rw [planeShift,← sum_erase_add _ _ (mem_univ k)]
  have h : two o f (plane k) (plane k) = 0 := by simp [two_eq,before]
  rw [h,mul_zero,add_zero]
  apply sum_congr rfl
  intro l hl
  have hn := (mem_erase.mp hl).1.symm
  rw [onPlane _ _ _ _ hn,onPlane _ _ _ _ hn,two,mul_add]

end BMSZ.Counting.CartanD.Langlands
