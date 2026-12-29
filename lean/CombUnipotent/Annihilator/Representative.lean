import CombUnipotent.Annihilator.LeftOrder

/-!
# Representatives of primitive ideals

This proves surjectivity in Counting 3.16, retaining the descent condition
in the source. No assertion about the fibres of the map is used here.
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
  [D₀ : BMSZ.LocalAssumptions.Duflo Z]

omit H in
include A D₀ in
theorem primitive_iff_live [W : BMSZ.LocalAssumptions.WallNumbers Z Q] (q : Q.Q)
    (hd : R.DominantWeight (lam+q.val)) (J : TwoSidedIdeal D.U) :
    PrimitiveAt (c.χ (lam+q.val)) J ↔
      ∃ w : R.weyl, Disjoint (R.descents lam w) (Q.wall lam q : Set _) ∧
        Z.ideal (lam+q.val) w = J := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := D₀.primitive c _ J h
    obtain ⟨v,⟨hv,ev⟩,_⟩ := W.lifting lam q hd w
    exact ⟨v,hv,by rw [ideal,ev,hw]⟩
  · rintro ⟨w,_,rfl⟩
    exact Z.primitive c A.centre.2 _ w

variable [N : BMSZ.LocalAssumptions.VermaNumbers Z]
  [U : BMSZ.LocalAssumptions.Twisting Z] [E : BMSZ.LocalAssumptions.RootImages R]

include P D₀ N U E in
/-- At a regular dominant point it suffices to use the integral summand.
The conclusion is independent of the choice of a positive representative. -/
theorem integral_representative (q : Q.Q) (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val)) (J : TwoSidedIdeal D.U)
    (h : PrimitiveAt (c.χ (lam+q.val)) J) :
    ∃ u : R.integralGroup lam, Z.ideal (lam+q.val) u.val = J := by
  obtain ⟨w,hw⟩ := D₀.primitive c _ J h
  obtain ⟨u,hu⟩ := Z.integral_cell P c lam w
  exact ⟨u,(Z.cell_ann P c lam q hr hd _ _ hu).trans hw⟩

include P D₀ N U E in
/-- The regular match of Counting 4.6. The class hypothesis on the real
group enters through primitivity for the pair. -/
theorem real_match {G : SmoothGroup} {F : RealFormData G D} {S : RealSetting F}
    (q : Q.Q) (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val)) {X : HCModule S} (s : X.Simple)
    (h : Generalized (c.χ (lam+q.val)) X.M) :
    ∃ u : R.integralGroup lam, Z.ideal (lam+q.val) u.val = X.M.ann :=
  Z.integral_representative P c lam q hr hd X.M.ann (HCModule.primitive s h)


end Standards
end BMSZ.Counting.Continuation.AV
