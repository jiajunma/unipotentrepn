import CombUnipotent.Annihilator.DescentPairing
import CombUnipotent.Annihilator.DescentWall
import CombUnipotent.Annihilator.JantzenEvaluation

/-! # The surviving columns of the actual regular direct matrix
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
    {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
    (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)

attribute [local instance] Flag.Roots.centre_input Standards.highest_input

/-- Evaluate multiplicities on the auxiliary full-lattice wall. The
regular coherent space and its direct matrix use the original lattice. -/
theorem paired_columns (a : R.positive) (ha : R.simpleIntegral lam a)
    (v : R.weyl) (hv : v.val a.val ∉ R.positive) (w : R.weyl) :
    (Z.irreducible P c lam).coord v ((Z.basis P c lam).b w) =
      (Z.irreducible P c lam).coord v ((Z.basis P c lam).b (w * R.reflection a)) := by
  obtain ⟨p,hr,hd⟩ := Q.regular lam R.root_geometry
  obtain ⟨q,hq,hz⟩ := R.single_integral_wall lam a ha
  let p' : R.fullWeights.Q := ⟨p.val,Q.integral p.prop⟩
  have hl := R.isolated_survives R.fullWeights lam q a hz v hv
  have hf := R.isolated_fixed R.fullWeights lam q a hz
  have hc (u : R.weyl) : Z.mult (lam+q.val) u v = Z.mult (lam+p.val) u v :=
    Z.wall_column R.fullWeights lam p' q hr hd hq v hl u
  have he : (w * R.reflection a).val (lam+q.val) = w.val (lam+q.val) :=
    congrArg w.val hf
  rw [Z.direct_full P c lam _ _ p hr hd,Z.direct_full P c lam _ _ p hr hd,← hc,← hc]
  unfold mult
  rw [he]

end BMSZ.Counting.Continuation.AV.Standards
