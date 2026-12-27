import CombUnipotent.Cartans.SpCover
import CombUnipotent.Cartans.BTranslation

/-! # Action of split signs in the determinant square-root model -/

noncomputable section

namespace BMSZ.Counting.CartanSp
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB
open scoped Classical

namespace Cover

variable {A : Type} [Fintype A]

/-- Pull back along a Weyl element on the diagonal sign subgroup. -/
def relabel (w : SignedPerm A) : group A →* group A where
  toFun x := ⟨(fun i ↦ project A x (w.π i), x.val.2),by
    change phase A x * phase A x = determinant A (fun i ↦ project A x (w.π i))
    rw [phase_sq]
    exact congrArg (fun u : ℤˣ ↦ (u.val : ℂ)) (Equiv.prod_comp w.π (project A x)).symm⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem relabel_signs (w : SignedPerm A) (x : group A) (i : A) :
    project A (relabel w x) i =
      if w.ε i = 1 then project A x (w.π i) else (project A x (w.π i))⁻¹ := by
  rw [Int.units_inv_eq_self,ite_self]
  rfl

/-- The second coordinate of a lift in the compact determinant square-root
model is central. The conjugation assertion uses only the diagonal
conjugation formula in the underlying group. -/
theorem conjugation {K : Type} [Group K] (j : (A → ℤˣ) →* K) (w : SignedPerm A)
    (n : K × ℂˣ)
    (hn : ∀ x, n.1⁻¹ * j x * n.1 = j (fun i ↦ x (w.π i))) (x : group A) :
    n⁻¹ * (j (project A x),x.val.2) * n =
      (j (project A (relabel w x)),(relabel w x).val.2) := by
  refine Prod.ext (hn (project A x)) ?_
  change n.2⁻¹ * x.val.2 * n.2 = x.val.2
  rw [mul_comm _ x.val.2,mul_assoc,inv_mul_cancel,mul_one]

theorem cross_extend (w : SignedPerm A) (m : ComponentChar A) (x : group A) :
    (extend (cross w m)).val x = (extend m).val (relabel w x) := rfl

/-- In a signed frame the integer shift of (4.5) is pulled back from
ordinary diagonal signs. It has no extra deck factor. -/
theorem twist (w : SignedPerm A) (y : Split A) (x : group A) :
    (extend (Split.character (Split.act w y))).val x =
      (extend (Split.character y)).val (relabel w x) *
        ∏ i, ((project A x (w.π i)).val : ℂ) ^ (y i).shift (w.ε i) := by
  rw [← cross_extend]
  change phase A x * (Split.character (Split.act w y)) (project A x) =
    phase A x * (cross w (Split.character y)) (project A x) * _
  rw [Split.equation_4_5,mul_assoc]

end Cover

end BMSZ.Counting.CartanSp
