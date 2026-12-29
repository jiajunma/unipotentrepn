import CombUnipotent.Annihilator.LeftOrder
import CombUnipotent.Annihilator.FamilyAV

/-! # Monotonicity on the double order before any orbit classification -/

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
  [Tw : BMSZ.LocalAssumptions.Twisting Z] [Rm : BMSZ.LocalAssumptions.RootImages R]


abbrev support (u : R.weyl) := P.familyAV c lam (Z.irreducible P c lam u)

omit Tw Rm in
theorem right_AV (u v : R.weyl)
    (h : edge (V := Coh (P.system c.χ lam)) (rightAction P c lam) (Z.irreducible P c lam) u v) :
    Z.support P c lam v ⊆ Z.support P c lam u := by
  obtain ⟨q,hr,hd⟩ := Q.regular lam A.geometry
  obtain ⟨g,hg⟩ := h
  let S := Z.support P c lam u
  have hmem : Z.irreducible P c lam u ∈ Y.CohS S P c lam := by
    apply (Z.cutoff P c lam u S q hr hd).mpr
    rw [← Z.family_AV P c lam u q hr hd]
  have he := Y.stable S P c lam (P.invariant c lam A.centre.2 T.invariantCharacters)
    (Q.integralIn lam g) _ hmem
  rw [Z.cutoff_span P c lam S q hr hd] at he
  rw [support,Z.family_AV P c lam v q hr hd]
  exact (in_basal _ _ _).mp he v hg

include N Tw Rm in
theorem left_AV (u v : R.weyl)
    (h : edge (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action (Z.irreducible P c lam) u v) :
    Z.support P c lam v ⊆ Z.support P c lam u := by
  obtain ⟨q,hr,hd⟩ := Q.regular lam A.geometry
  have hh := Z.left_edge P c lam q hr hd u v h
  rw [support,support,Z.family_AV P c lam v q hr hd,Z.family_AV P c lam u q hr hd]
  exact D.pbw.antitone hh

abbrev below (u v : R.weyl) :=
  both (W := Coh (P.system c.χ lam)) (Z.basis P c lam).action (rightAction P c lam)
    (Z.irreducible P c lam) u v

def doubleSpan (u : R.weyl) : Submodule ℂ (Coh (P.system c.χ lam)) :=
  basal (V := Coh (P.system c.χ lam)) (Z.irreducible P c lam) {v | Z.below P c lam u v}

include N Tw Rm in
theorem reach_AV (u v : R.weyl) (h : Z.below P c lam u v) :
    Z.support P c lam v ⊆ Z.support P c lam u := by
  induction h with
  | refl => exact Set.Subset.rfl
  | tail _ e ih =>
    rcases e with e | e
    · exact (Z.left_AV P c lam _ _ e).trans ih
    exact (Z.right_AV P c lam _ _ e).trans ih

include N Tw Rm in
theorem double_AV (u v : R.weyl) (h : v ∈ Z.doubleCell P c lam u) :
    Z.support P c lam u = Z.support P c lam v :=
  Set.Subset.antisymm (Z.reach_AV P c lam v u h.2) (Z.reach_AV P c lam u v h.1)

end Standards
end BMSZ.Counting.Continuation.AV
