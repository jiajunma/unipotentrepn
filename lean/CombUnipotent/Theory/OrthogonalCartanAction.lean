import CombUnipotent.Theory.OrthogonalCartanCompact

/-! # The actual action of compact representatives on both isotropic halves -/

noncomputable section

namespace BMSZ.Theory.OrthogonalCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open GenuineCartan (Plane scale)
open ClassicalSpace (Coord orthogonal)
open FineMatrix.RealO (split split_pad pad split_dot split_star)
open scoped Classical ComplexConjugate

open SignedPerm (parity parity_sq)
variable {n r : ℕ} (g : SignedPerm (Fin n))

def swap (v : Plane n) : Plane n :=
  (fun i ↦ if g.ε i = 1 then v.1 (g.π i) else v.2 (g.π i),
   fun i ↦ if g.ε i = 1 then v.2 (g.π i) else v.1 (g.π i))

theorem swap_add (v : Plane n) :
    permute g.π (v.1+v.2) = (swap g v).1 + (swap g v).2 := by
  funext i
  by_cases h : g.ε i = 1 <;> simp [permute,swap,h,add_comm]

theorem swap_sub (v : Plane n) :
    signs g (permute g.π (v.1-v.2)) = (swap g v).1 - (swap g v).2 := by
  funext i
  rcases g.signs i with h|h <;> norm_num [signs,permute,swap,h]

theorem compact_witt (v : Witt n r) :
    (compact g r).val (witt n r v) = witt n r (swap g v.1,signs (tail g r) v.2) := by
  apply Prod.ext
  · exact swap_add g v.1
  apply (split n r).injective
  change split n r (negativePart g r ((split n r).symm (v.1.1-v.1.2,v.2))) =
    split n r ((split n r).symm ((swap g v.1).1-(swap g v.1).2,signs (tail g r) v.2))
  rw [split_negative,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,swap_sub]

theorem swap_scale (a : Torus n) (v : Plane n) :
    swap g (scale a v) = scale (pull g a) (swap g v) := by
  ext i <;> by_cases he : g.ε i = 1 <;> simp [swap,scale,SplitVogan.pull_apply,he]

def representative (r : ℕ) : (orthogonal n (n+r)).realGroup :=
  ⟨(compact g r).val,(compact g r).property.1⟩

theorem action (a : Torus n) :
    representative g r * axis n r a = axis n r (pull g a) * representative g r := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  obtain ⟨v,rfl⟩ := (witt n r).surjective x
  change (compact g r).val (diagonal r a (witt n r v)) =
    diagonal r (pull g a) ((compact g r).val (witt n r v))
  rw [diagonal_witt,compact_witt,compact_witt,diagonal_witt,swap_scale]

end BMSZ.Theory.OrthogonalCartan
