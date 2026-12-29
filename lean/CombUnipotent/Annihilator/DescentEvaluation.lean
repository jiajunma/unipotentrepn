import CombUnipotent.Annihilator.DescentCoherent

/-! # Singular evaluation in terms of the actual sign of coherent continuation
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
    {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
    (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)

attribute [local instance] Flag.Roots.centre_input Standards.highest_input

/-- The evaluation in 3.15 using 3.13(ii). The polynomial criterion
in 3.13(i) is not used. -/
theorem jantzen_coherent (w : R.weyl) (q : Q.Q) (hd : R.DominantWeight (lam+q.val)) :
    (Z.irreducible P c lam w).val q =
      if Disjoint (Z.coherentDescents P c lam w) (Q.wall lam q : Set _)
      then Z.simple (w.val (lam+q.val)) else 0 := by
  rw [Z.coherent_descents]
  exact Z.lemma_3_15 P c lam q hd w

end BMSZ.Counting.Continuation.AV.Standards
