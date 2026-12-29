import CombUnipotent.Annihilator.RealTests
import CombUnipotent.Annihilator.TestZero

/-! # The same annihilator on the wall for a simple pair specialization -/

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
    {q p : Q.Q}

omit B₀ D₀ Tw Rm in
include W N Top BG in
theorem zero_not_live (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val)) (hp : R.DominantWeight (lam+p.val))
    (x : Coh (U.product.system c.χ lam)) (i : labels X c lam q)
    (hx : x.val q = irrBasis J i.val) (hz : x.val p = 0) (u : R.integralGroup lam)
    (ha : (X.obj i.val).M.ann = Z.ideal (lam+q.val) u.val) :
    ¬ Disjoint (R.descents lam u.val) (Q.wall lam p : Set _) := by
  have := H.geometry.finite
  let : Fintype (R.integralGroup lam) := Fintype.ofFinite _
  intro hu
  have he := Z.test_zero P c lam U.product (fun j ↦ (X.simple j).1) hp x hz u hu
  have ht := (U.regular_transfer c lam Z P hr hd x i hx u.val ha u.val).mp he
  exact (Z.integralBlock P c lam).detects (Z.irreducible P c lam)
    (Z.integral_member P c lam u) ht

omit B₀ in
include W N Top BG D₀ Tw Rm in
theorem match_wall (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val)) (hp : R.DominantWeight (lam+p.val))
    (x : Coh (U.product.system c.χ lam)) (i : labels X c lam q) (j : labels X c lam p)
    (hx : x.val q = irrBasis J i.val) (hy : x.val p = irrBasis J j.val)
    (u : R.integralGroup lam) (ha : (X.obj i.val).M.ann = Z.ideal (lam+q.val) u.val) :
    Disjoint (R.descents lam u.val) (Q.wall lam p : Set _) ∧
      (X.obj j.val).M.ann = Z.ideal (lam+p.val) u.val := by
  obtain ⟨v,hv,hb⟩ := Z.integral_live P c lam p hp _ (HCModule.primitive (X.simple j.val) j.prop)
  have h₁ := U.match_reach c lam Z P hr hd hp x i j hx hy u v ha hb.symm hv
  have hu : Disjoint (R.descents lam u.val) (Q.wall lam p : Set _) := by
    apply (Z.wall_live lam p _).mp
    intro he
    apply (Z.wall_live lam p _).mpr hv
    apply top_unique
    exact he.ge.trans (Z.wall_le P c lam p hp _ _ h₁)
  have h₂ : reach (V := Coh (P.system c.χ lam))
      (Z.basis P c lam).action (Z.irreducible P c lam) v.val u.val := by
    have := H.geometry.finite
    let : Fintype (R.integralGroup lam) := Fintype.ofFinite _
    by_contra hn
    have he := (U.transfer_test c lam Z P hp x j hy _ hv hb.symm u hu).mpr
      (Z.vanish_integral P c lam v _ hn)
    have ht := (U.regular_transfer c lam Z P hr hd x i hx _ ha u.val).mp he
    exact (Z.integralBlock P c lam).detects (Z.irreducible P c lam)
      (Z.integral_member P c lam u) ht
  have he := Z.wall_ann P c lam p hp u.val v.val ⟨h₁,h₂⟩
  rw [Standards.wallIdeal,Standards.wallIdeal,ite_eq_left hu,ite_eq_left hv,hb] at he
  exact ⟨hu,he.symm⟩

end RealProducts
end BMSZ.Counting.Continuation.AV
