import CombUnipotent.Annihilator.ProjectLists
import CombUnipotent.Annihilator.IsolatingWeight
import CombUnipotent.Annihilator.VermaCoherence

/-! # Translation to a wall on every Verma row
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q}
  {I : Type} {Y : HighestLabels B I} (Z : Standards R Y) (P : Products T Y.obj)

include P in
theorem to_wall (c : Central R) (lam : B.Weight) (p q : Q.Q)
    (hr : R.RegularWeight (lam+p.val)) (hdp : R.DominantWeight (lam+p.val))
    (hd : R.DominantWeight (lam+q.val)) :
    ∃ A : End ℂ (KGroup I), ∃ a : I → List I,
      (∀ i, A (irrBasis I i) = classOf (a i)) ∧ ∀ u : R.weyl,
        A (Z.verma (u.val (lam+p.val))) = Z.verma (u.val (lam+q.val)) := by
  obtain ⟨f, hf⟩ := T.isolating c lam p q hr hdp hd
  obtain ⟨a, ha⟩ := P.project_lists c lam q f
  refine ⟨(Products.project Y.obj (c.χ (lam+q.val))).comp (P.tensor f), a, ha, ?_⟩
  intro u
  exact hf.value P (fun i ↦ (Y.simple i).1)
    (Z.family P c lam R.centre_orbits T.invariantCharacters (Z.tensor_identity P) u)

end BMSZ.Counting.Continuation.AV.Standards
