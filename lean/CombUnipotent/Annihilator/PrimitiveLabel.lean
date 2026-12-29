import CombUnipotent.Annihilator.OrbitLabel
import CombUnipotent.Annihilator.Representative

/-!
# Counting 3.26 by the least-degree test

A live representative is enough even for a singular infinitesimal
character. The orbit is uniquely specified by the two-sided span
and the polynomial Springer realization.
-/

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
  [Pr : BMSZ.LocalAssumptions.PrimitiveOrbit D]

  [Sl : BMSZ.LocalAssumptions.OrbitalSlices R]
  [PB : BMSZ.LocalAssumptions.OrdinaryBasis R]
  [Gr : BMSZ.LocalAssumptions.GradedTerms R]
  [Tw : BMSZ.LocalAssumptions.Twisting Z] [Rm : BMSZ.LocalAssumptions.RootImages R]
  [Ht : BMSZ.LocalAssumptions.OrbitalPolynomials R]

open Flag.Roots

variable [W : BMSZ.LocalAssumptions.WallNumbers Z Q]

/-- A test for a primitive label made from an actual annihilator, a
surviving specialization and a Weyl span. No variety enters the test. -/
def LabelAt (q : Q.Q) (J : TwoSidedIdeal D.U) (O : D.Orbit) : Prop :=
  ∃ u : R.weyl, Disjoint (R.descents lam u) (Q.wall lam q : Set _) ∧
    Z.ideal (lam+q.val) u = J ∧ Z.Corresponds P c lam u O

include W Tw Rm Sl PB Gr Pr Ht in
theorem labelled_variety (q : Q.Q) (hd : R.DominantWeight (lam+q.val))
    (J : TwoSidedIdeal D.U) (O : D.Orbit) (h : Z.LabelAt P c lam q J O) :
    D.pbw.variety J = O.variety := by
  obtain ⟨u,hu,rfl,he⟩ := h
  rw [(Z.corresponds_iff P c lam u O).mp he]
  exact Z.singular_support P c lam q hd u hu

include W Tw Rm Sl PB Gr Pr Ht in
theorem unique_label (q : Q.Q) (hd : R.DominantWeight (lam+q.val))
    (J : TwoSidedIdeal D.U) {O O' : D.Orbit}
    (h : Z.LabelAt P c lam q J O) (h' : Z.LabelAt P c lam q J O') : O = O' := by
  have he := (Z.labelled_variety P c lam q hd J O h).symm.trans
    (Z.labelled_variety P c lam q hd J O' h')
  exact Sl.separation B.reductive O O' he.le (congrArg DualSpace.dim he)

include W Tw Rm Sl PB Gr Pr Ht in
theorem primitive_label [Du : BMSZ.LocalAssumptions.Duflo Z]
    (q : Q.Q) (hd : R.DominantWeight (lam+q.val)) (J : TwoSidedIdeal D.U)
    (h : PrimitiveAt (c.χ (lam+q.val)) J) : ∃! O, Z.LabelAt P c lam q J O := by
  obtain ⟨u,hu,he⟩ := (Z.primitive_iff_live c lam q hd J).mp h
  obtain ⟨O,hO,_⟩ := Z.unique_orbit P c lam u
  have hL : Z.LabelAt P c lam q J O := ⟨u,hu,he,hO⟩
  exact ⟨O,hL,fun O' h' ↦ Z.unique_label P c lam q hd J h' hL⟩

include W Tw Rm Sl PB Gr Pr Ht in
/-- The primitive ideal formula with the least-degree description
of the label. It applies to arbitrary dominant points in the coset. -/
theorem primitive_formula [Du : BMSZ.LocalAssumptions.Duflo Z]
    (q : Q.Q) (hd : R.DominantWeight (lam+q.val)) (J : TwoSidedIdeal D.U)
    (h : PrimitiveAt (c.χ (lam+q.val)) J) :
    ∃! O, Z.LabelAt P c lam q J O ∧ D.pbw.variety J = O.variety := by
  obtain ⟨O,hO,hu⟩ := Z.primitive_label P c lam q hd J h
  exact ⟨O,⟨hO,Z.labelled_variety P c lam q hd J O hO⟩,fun O' h' ↦ hu O' h'.1⟩

end Standards
end BMSZ.Counting.Continuation.AV
