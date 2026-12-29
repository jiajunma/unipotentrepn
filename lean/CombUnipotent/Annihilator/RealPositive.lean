import CombUnipotent.Annihilator.RealBasis
import CombUnipotent.Annihilator.SymmetricShift

/-!
# Determining the same real basis at every regular dominant point

A genuine projective image gives positivity in one direction. Reversing
the separation gives the converse. This uses no real character formula.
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

variable {q p : Q.Q}

include Z P B₀ N Top BG in
theorem single_positive (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val))
    (hp : R.RegularWeight (lam+p.val)) (hdp : R.DominantWeight (lam+p.val))
    (sep : (Q.weights lam).Separates q p) (i : labels X c lam q) :
    Genuine (irrBasis J) ((U.regularBasis c lam Z P q hr i).val p) := by
  have := R.root_geometry.finite
  obtain ⟨s,hs⟩ := Points.exists_points Q lam q
  obtain ⟨E,_,split⟩ := BG.simultaneous lam q p s hs hd hp hdp
  obtain ⟨t⟩ := Z.dominant_value P c lam U.product hs hr hd hp hdp sep split
    (fun j ↦ (X.simple j).1) i.val i.prop _ (U.basis_value c lam Z P q hr i)
  exact ⟨t.factors,t.formula⟩

include Z P N Top BG in
theorem positive_shift (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val))
    (hp : R.RegularWeight (lam+p.val)) (hdp : R.DominantWeight (lam+p.val))
    (sep : (Q.weights lam).Separates q p) (x : Coh (U.product.system c.χ lam))
    (hx : Genuine (irrBasis J) (x.val q)) : Genuine (irrBasis J) (x.val p) := by
  let ev : Coh (U.product.system c.χ lam) →ₗ[ℂ] KGroup J :=
    (chart (U.product.invariant c lam H.centre.2 T.invariantCharacters)).value p
  exact Genuine.preserves ev (U.single_positive c lam Z P hr hd hp hdp sep)
    ((U.genuine_at c lam Z P q hr x).mp hx)

include Z P N Top BG in
/-- Through a common regular dominant translate there is no residual
separation condition on the two original points. -/
theorem positive (hr : R.RegularWeight (lam+q.val)) (hd : R.DominantWeight (lam+q.val))
    (hp : R.RegularWeight (lam+p.val)) (hdp : R.DominantWeight (lam+p.val))
    (x : Coh (U.product.system c.χ lam)) (hx : Genuine (irrBasis J) (x.val q)) :
    Genuine (irrBasis J) (x.val p) := by
  obtain ⟨t,ht,htd,a,b⟩ := Q.auxiliary_two lam R.root_geometry q p
  have hx' := U.positive_shift c lam Z P hr hd ht htd a x hx
  exact U.positive_shift c lam Z P ht htd hp hdp
    ((Q.weights lam).reciprocal b (Q.free lam R.root_geometry hp)) x hx'

include Z P N Top BG in
theorem genuine_change (hr : R.RegularWeight (lam+q.val)) (hd : R.DominantWeight (lam+q.val))
    (hp : R.RegularWeight (lam+p.val)) (hdp : R.DominantWeight (lam+p.val))
    (i : labels X c lam q) :
    Genuine (U.regularBasis c lam Z P p hp) (U.regularBasis c lam Z P q hr i) := by
  rw [← U.genuine_at]
  apply U.positive c lam Z P hr hd hp hdp
  rw [U.basis_value]
  exact Genuine.single _

include Z P N Top BG in
theorem based_change (hr : R.RegularWeight (lam+q.val)) (hd : R.DominantWeight (lam+q.val))
    (hp : R.RegularWeight (lam+p.val)) (hdp : R.DominantWeight (lam+p.val))
    (i : labels X c lam q) :
    ∃ j, U.regularBasis c lam Z P q hr i = U.regularBasis c lam Z P p hp j :=
  Genuine.simple _ _ (U.genuine_change c lam Z P hr hd hp hdp)
    (U.genuine_change c lam Z P hp hdp hr hd) i

include Z P N Top BG in
/-- The coherent families of regular simple classes. Each label refers
to a simple pair, including the compact component action. -/
theorem simple_at (hr : R.RegularWeight (lam+q.val)) (hd : R.DominantWeight (lam+q.val))
    (hp : R.RegularWeight (lam+p.val)) (hdp : R.DominantWeight (lam+p.val))
    (i : labels X c lam q) :
    ∃! j : labels X c lam p,
      (U.regularBasis c lam Z P q hr i).val p = irrBasis J j.val := by
  obtain ⟨j,hj⟩ := U.based_change c lam Z P hr hd hp hdp i
  rw [hj,U.basis_value]
  exact ⟨j,rfl,fun y he ↦ Subtype.ext ((irrBasis J).injective he.symm)⟩

end RealProducts
end BMSZ.Counting.Continuation.AV
