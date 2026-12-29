import CombUnipotent.Annihilator.Embedding

/-!
# The projective tests on the actual continuation representations

No filtration, wall or Cartan comparison on the real side is supplied.
The choice below is made in one regular fibre.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q}
    {I J : Type} {Y : HighestLabels B I} {A : SmoothGroup} {F : RealFormData A D}
    {S : RealSetting F} {X : RealLabels S J}

namespace RealProducts
variable (U : RealProducts T X) (c : Central R) (lam : B.Weight)
    (Z : Standards R Y) (P : Products T Y.obj)
    [H : BMSZ.LocalAssumptions.RootAndCentre R]
    [C : BMSZ.LocalAssumptions.FiniteCharacters T]
    [V : BMSZ.LocalAssumptions.HighestCharacters Z]
    [B₀ : BMSZ.LocalAssumptions.FunctorTest Z P U c]
    [N : BMSZ.LocalAssumptions.VermaNumbers Z]
    [Top : BMSZ.LocalAssumptions.VermaTop Z]
    [BG : BMSZ.LocalAssumptions.ProjectiveReal Z P U c]
    [W : BMSZ.LocalAssumptions.WallNumbers Z Q] [D₀ : BMSZ.LocalAssumptions.Duflo Z]
    [Tw : BMSZ.LocalAssumptions.Twisting Z] [Rm : BMSZ.LocalAssumptions.RootImages R]
    (q : Q.Q) (hr : R.RegularWeight (lam+q.val)) (hd : R.DominantWeight (lam+q.val))

/-- Choose a highest weight representative in the integral summand. -/
def matchLabel (i : labels X c lam q) : R.integralGroup lam :=
  Classical.choose (Z.real_match P c lam q hr hd (X.simple i.val) i.prop)

omit W Top BG B₀ in
theorem match_ideal (i : labels X c lam q) :
    (X.obj i.val).M.ann = Z.ideal (lam+q.val) (matchLabel c lam Z P q hr hd i).val :=
  (Classical.choose_spec (Z.real_match P c lam q hr hd (X.simple i.val) i.prop)).symm

def matchIndex (i : labels X c lam q) : R.weyl := (matchLabel c lam Z P q hr hd i).val

/-- The cell attached to a simple family by the regular correspondence. -/
def matchedCell (i : labels X c lam q) : Set R.weyl :=
  Z.leftCell P c lam (matchIndex c lam Z P q hr hd i)

include W Top BG in
theorem matchedCell_regular (i : labels X c lam q) (u : R.weyl)
    (hu : u ∈ matchedCell c lam Z P q hr hd i)
    (p : Q.Q) (hp : R.RegularWeight (lam+p.val)) (hdp : R.DominantWeight (lam+p.val)) :
    ∃ j : labels X c lam p, (U.regularBasis c lam Z P q hr i).val p = irrBasis J j.val ∧
      (X.obj j.val).M.ann = Z.ideal (lam+p.val) u := by
  obtain ⟨j,hj,_⟩ := U.simple_at c lam Z P hr hd hp hdp i
  exact ⟨j,hj,(U.match_regular c lam Z P hr hd hp hdp _ i j
    (U.basis_value c lam Z P q hr i) hj _ (match_ideal c lam Z P q hr hd i)).trans
      (Z.cell_ann P c lam p hp hdp _ _ hu)⟩

variable [Fintype (R.integralGroup lam)]

include W Top BG in
theorem projectives :
    Projectives (V := Coh (U.product.system c.χ lam)) (W := Coh (P.system c.χ lam))
      (D := Z.integralBlock P c lam) (U.product.integralAction c lam)
      (U.regularBasis c lam Z P q hr) (Z.irreducible P c lam)
      (matchIndex (X := X) c lam Z P q hr hd) := by
  refine ⟨fun i ↦ Z.integral_member P c lam (matchLabel c lam Z P q hr hd i),?_,?_⟩
  · exact fun y i ↦ U.regular_transfer c lam Z P hr hd _ i (U.basis_value c lam Z P q hr i)
      _ (match_ideal c lam Z P q hr hd i) y
  · exact fun y i ↦ U.positive_test c lam Z P hr hd y i

include W Top BG hd in
/-- For every ideal, all the coefficient maps respect the corresponding
subspaces at this regular parameter. -/
theorem ideal_coefficient (L : TwoSidedIdeal D.U)
    (f : Coh (U.product.system c.χ lam) →ₗ[ℂ] ℂ) :
    ∀ x ∈ basal (U.regularBasis c lam Z P q hr)
      {i | L ≤ (X.obj i.val).M.ann},
      (Z.integralBlock P c lam).coefficient (V := Coh (U.product.system c.χ lam))
        (U.product.integralAction c lam) f x ∈
        basal (Z.irreducible P c lam) {v | L ≤ Z.ideal (lam+q.val) v} :=
  (U.projectives c lam Z P q hr hd).ideal_fibre (fun i ↦ (X.obj i.val).M.ann)
    (Z.ideal (lam+q.val)) (match_ideal c lam Z P q hr hd) (Z.left_le P c lam q hr hd) L f

end RealProducts
end BMSZ.Counting.Continuation.AV
