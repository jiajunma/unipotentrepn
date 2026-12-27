import CombUnipotent.Cartans.RealMatrixSpImaginary
import CombUnipotent.Cartans.RealParameterSpLift

/-! # The imaginary shift selected by the actual symplectic Cartan involution -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open RealMatrix Standard Imaginary
open CartanB.Langlands.Chamber (Plane plane direction paired)

variable {t k n : ℕ} {A : Type} [Fintype A]
  (o : Axis t k A ≃ Fin n) (q : SignedPerm (Axis t k A))

local notation "D" => Chart.data (Chart.realSympl t k A)

def pairSum (j : Fin t) : ℤ :=
  if (D).generator (member j false false) (member j true false) ∈ (D).space.k then
    (paired o q j).val else 0

def compactSum (i : Plane k 0) : ℤ :=
  (if (D).generator (circle i false) (circle i false) ∈ (D).space.k then
    2 * (CartanB.unitSign q (plane i)).val else 0) +
    ∑ j ∈ univ.erase i,
      ((if (D).generator (circle i false) (circle j false) ∈ (D).space.k then
        (direction o q true (plane i) (plane j)).val else 0) +
       (if (D).generator (circle i false) (circle j true) ∈ (D).space.k then
        (direction o q false (plane i) (plane j)).val else 0))

theorem pairSum_eq (j : Fin t) : pairSum o q j = 0 := by
  apply ite_eq_right
  rw [((Chart.realSympl t k A).pair_grade j false).1]
  norm_num [Chart.realSympl,Signs.sp]

theorem compactSum_eq (i : Plane k 0) : compactSum o q i = Chamber.compact o q i := by
  have he (j : Plane k 0) (b : Bool) :
      (D).generator (circle i false) (circle j b) ∈ (D).space.k ↔ b = true := by
    rw [((Chart.realSympl t k A).circle_grade i j false b (.inr rfl)).1]
    cases b <;> norm_num [Chart.compactPair,Chart.realSympl,Signs.sp]
  simp [compactSum,he,Chamber.compact]

def fromSpace (o : Axis t k A ≃ Fin n) : Roots t k A :=
  fun f ↦ { Chamber.roots o f with
    compactPair := pairSum o f
    compact := compactSum o f }

theorem fromSpace_eq : fromSpace o = Chamber.roots o := by
  funext f
  have hp : pairSum o f = fun _ ↦ 0 := funext (pairSum_eq o f)
  have hc : compactSum o f = Chamber.compact o f := funext (compactSum_eq o f)
  rw [fromSpace,hp,hc]
  rfl

theorem fromSpace_covariant : Covariant (fromSpace o) := by
  rw [fromSpace_eq]
  exact Chamber.covariant _

end BMSZ.Counting.CartanSp.Langlands
