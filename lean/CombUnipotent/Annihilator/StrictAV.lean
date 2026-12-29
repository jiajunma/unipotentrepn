import CombUnipotent.Annihilator.StrictVariety
import CombUnipotent.Annihilator.ReverseOrder
import CombUnipotent.Annihilator.SingularAV

/-! # The strict containment in Counting 3.29 before attaching the orbit names -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
  [A : BMSZ.LocalAssumptions.RootAndCentre R]
  [C : BMSZ.LocalAssumptions.FiniteCharacters T]
  [H : BMSZ.LocalAssumptions.HighestCharacters Z]
  [N : BMSZ.LocalAssumptions.VermaNumbers Z]
  [W : BMSZ.LocalAssumptions.WallNumbers Z Q]
  [Top : BMSZ.LocalAssumptions.VermaTop Z]
  [Tw : BMSZ.LocalAssumptions.Twisting Z] [Rm : BMSZ.LocalAssumptions.RootImages R]
  [BG : BMSZ.LocalAssumptions.ProjectiveHigh Z P c]


include N W Top Tw Rm BG in
theorem strict_ideal (q : Q.Q) (hd : R.DominantWeight (lam+q.val)) (u v : R.weyl)
    (hu : Disjoint (R.descents lam u) (Q.wall lam q : Set _))
    (hv : Disjoint (R.descents lam v) (Q.wall lam q : Set _))
    (h : Z.leftSpan P c lam v < Z.leftSpan P c lam u) :
    Z.ideal (lam+q.val) u < Z.ideal (lam+q.val) v := by
  have e : Z.wallIdeal lam q u < Z.wallIdeal lam q v :=
    lt_of_le_not_ge ((Z.wall_order P c lam q hd u v hv).mpr h.le)
      (fun he ↦ h.not_ge ((Z.wall_order P c lam q hd v u hu).mp he))
  simpa only [wallIdeal,ite_eq_left hu,ite_eq_left hv] using e

include N W Top Tw Rm BG in
theorem strict_AV (u v : R.weyl) (h : Z.leftSpan P c lam v < Z.leftSpan P c lam u) :
    P.familyAV c lam (Z.irreducible P c lam v) ⊂ P.familyAV c lam (Z.irreducible P c lam u) := by
  obtain ⟨p,hr,hd⟩ := Q.regular lam A.geometry
  have hi := Z.strict_ideal P c lam p hd u v (Z.live_regular lam p hr hd u)
    (Z.live_regular lam p hr hd v) h
  rw [Z.family_AV P c lam v p hr hd,Z.family_AV P c lam u p hr hd]
  exact D.pbw.strict_variety (prime (Z.primitive c A.centre.2 _ u)) hi (Z.ideal_ne_top _ v)

end Standards
end BMSZ.Counting.Continuation.AV
