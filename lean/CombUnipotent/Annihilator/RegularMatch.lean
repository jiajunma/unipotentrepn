import CombUnipotent.Annihilator.TestTransfer

/-! # One highest weight cell over all regular dominant parameters -/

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
    [W : BMSZ.LocalAssumptions.WallNumbers Z Q]
    {q p : Q.Q}

omit B₀ in
include W N Top BG in
/-- A match at a second parameter is forced into the left span of any
given match at the first regular parameter. The second can be singular. -/
theorem match_reach (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val)) (hdp : R.DominantWeight (lam+p.val))
    (x : Coh (U.product.system c.χ lam)) (i : labels X c lam q) (j : labels X c lam p)
    (hx : x.val q = irrBasis J i.val) (hy : x.val p = irrBasis J j.val)
    (u v : R.integralGroup lam)
    (ha : (X.obj i.val).M.ann = Z.ideal (lam+q.val) u.val)
    (hb : (X.obj j.val).M.ann = Z.ideal (lam+p.val) v.val)
    (hv : Disjoint (R.descents lam v.val) (Q.wall lam p : Set _)) :
    reach (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action
      (Z.irreducible P c lam) u.val v.val := by
  have := H.geometry.finite
  let : Fintype (R.integralGroup lam) := Fintype.ofFinite _
  by_contra hn
  have h₁ := (U.regular_transfer c lam Z P hr hd x i hx u.val ha v.val).mpr
    (Z.vanish_integral P c lam u _ hn)
  have h₂ := (U.transfer_test c lam Z P hdp x j hy v.val hv hb v hv).mp h₁
  exact (Z.integralBlock P c lam).detects (Z.irreducible P c lam)
    (Z.integral_member P c lam v) h₂

variable [D₀ : BMSZ.LocalAssumptions.Duflo Z]
  [Tw : BMSZ.LocalAssumptions.Twisting Z] [Rm : BMSZ.LocalAssumptions.RootImages R]

omit B₀ in
include W N Top BG D₀ Tw Rm in
theorem match_regular (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val))
    (hp : R.RegularWeight (lam+p.val)) (hdp : R.DominantWeight (lam+p.val))
    (x : Coh (U.product.system c.χ lam)) (i : labels X c lam q) (j : labels X c lam p)
    (hx : x.val q = irrBasis J i.val) (hy : x.val p = irrBasis J j.val)
    (u : R.integralGroup lam) (ha : (X.obj i.val).M.ann = Z.ideal (lam+q.val) u.val) :
    (X.obj j.val).M.ann = Z.ideal (lam+p.val) u.val := by
  obtain ⟨v,hv⟩ := Z.real_match P c lam p hp hdp (X.simple j.val) j.prop
  have e : v.val ∈ Z.leftCell P c lam u.val :=
    ⟨U.match_reach c lam Z P hr hd hdp x i j hx hy u v ha hv.symm
      (Z.live_regular lam p hp hdp v.val),
     U.match_reach c lam Z P hp hdp hd x j i hy hx v u hv.symm ha
      (Z.live_regular lam q hr hd u.val)⟩
  exact hv.symm.trans (Z.cell_ann P c lam p hp hdp _ _ e).symm

include W N Top BG D₀ Tw Rm in
/-- The regular part of 4.6 with one label for the whole coset. -/
theorem regular_match (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val)) (i : labels X c lam q) :
    ∃ u : R.integralGroup lam, ∀ p : Q.Q,
      R.RegularWeight (lam+p.val) → R.DominantWeight (lam+p.val) →
      ∃ j : labels X c lam p,
        (U.regularBasis c lam Z P q hr i).val p = irrBasis J j.val ∧
        (X.obj j.val).M.ann = Z.ideal (lam+p.val) u.val := by
  obtain ⟨u,hu⟩ := Z.real_match P c lam q hr hd (X.simple i.val) i.prop
  refine ⟨u,fun p hp hdp ↦ ?_⟩
  obtain ⟨j,hj,_⟩ := U.simple_at c lam Z P hr hd hp hdp i
  exact ⟨j,hj,U.match_regular c lam Z P hr hd hp hdp _ i j
    (U.basis_value c lam Z P q hr i) hj u hu.symm⟩

end RealProducts
end BMSZ.Counting.Continuation.AV
