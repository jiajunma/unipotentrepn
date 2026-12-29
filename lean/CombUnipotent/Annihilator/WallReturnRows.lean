import CombUnipotent.Annihilator.WallReturning
import CombUnipotent.Annihilator.ProjectWeights
import CombUnipotent.Annihilator.ProjectLists
import CombUnipotent.Annihilator.VermaCoherence

/-! # Translation out of the wall with all weights and repeated rows
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q}
  {I : Type} {Y : HighestLabels B I} (Z : Standards R Y) (P : Products T Y.obj)

include P in
theorem out_of_wall [Fintype R.weyl] (c : Central R) (lam : B.Weight) (p q : Q.Q)
    (hr : R.RegularWeight (lam+p.val)) (hdp : R.DominantWeight (lam+p.val))
    (hd : R.DominantWeight (lam+q.val)) :
    ∃ E : End ℂ (KGroup I), ∃ b : I → List I, ∃ l : List Q.Q,
      (∀ i, E (irrBasis I i) = classOf (b i)) ∧ p-q ∈ l ∧
      (∀ β ∈ l, ∃ w : R.weyl, w.val (lam+p.val) = lam+q.val+β.val ∧
        w.val (lam+q.val) = lam+q.val) ∧
      ∀ u : R.weyl, E (Z.verma (u.val (lam+q.val))) =
        (l.map (fun β ↦ Z.verma (u.val (lam+q.val+β.val)))).sum := by
  obtain ⟨f, l, hl, hp, hw⟩ := T.returning c lam p q hr hdp hd
  obtain ⟨b, hb⟩ := P.project_lists c lam p f
  refine ⟨(Products.project Y.obj (c.χ (lam+p.val))).comp (P.tensor f),
    b, l, hb, hp, hw, ?_⟩
  intro u
  let x := Z.family P c lam R.centre_orbits T.invariantCharacters (Z.tensor_identity P) u
  have h := P.project_weights c lam q p f (fun i ↦ (Y.simple i).1) x
  rw [← hl, Multiset.map_coe, Multiset.sum_coe] at h
  refine h.trans ?_
  change (l.map (fun β ↦ Z.verma (u.val (lam+(q+β).val)))).sum = _
  simp only [AddSubgroup.coe_add, add_assoc]

end BMSZ.Counting.Continuation.AV.Standards
