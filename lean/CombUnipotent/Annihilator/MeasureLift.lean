import CombUnipotent.Annihilator.MeanWall

/-! # The required support condition from one inclusion of annihilators at the input -/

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
    [N : BMSZ.LocalAssumptions.VermaNumbers Z]
    [Top : BMSZ.LocalAssumptions.VermaTop Z]
    [BG : BMSZ.LocalAssumptions.ProjectiveReal Z P U c]
    [W : BMSZ.LocalAssumptions.WallNumbers Z Q]
    (q : Q.Q) (hd : R.DominantWeight (lam+q.val))
    (u : R.integralGroup lam) (hu : Disjoint (R.descents lam u.val) (Q.wall lam q : Set _))

variable [Fintype (R.integralGroup lam)]

include W N Top BG hd hu in
theorem lift_test (i : labels X c lam q) (h : Z.ideal (lam+q.val) u.val ≤ (X.obj i.val).M.ann)
    (x : Coh (U.product.system c.χ lam)) (e : x.val q = irrBasis J i.val)
    (v : R.integralGroup lam)
    (hv : Disjoint (R.descents lam v.val) (Q.wall lam q : Set _))
    (hn : ¬ reach (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action
      (Z.irreducible P c lam) u.val v.val) :
    Z.integralTest P c lam U.product v.val x = 0 := by
  have := R.root_geometry.finite
  obtain ⟨p,hr,hp,sep⟩ := Q.auxiliary lam R.root_geometry q
  obtain ⟨s,hs⟩ := Points.exists_points Q lam q
  obtain ⟨E,h₁,h₂⟩ := BG.simultaneous lam q p s hs hd hr hp
  obtain ⟨a⟩ := Z.integral_value P c lam U.product hs hd hr hp sep h₂
    (fun j ↦ (X.simple j).1) i.val i.prop x e v hv
  obtain ⟨b⟩ := Z.high_value P c lam hs hd hr hp sep h₁ u.val hu v hv
  apply (U.product.regular_zero c lam (fun j ↦ (X.simple j).1) hr _).mpr
  apply a.zero_iff.mpr
  apply (E _).monotone (M := Y.obj (Z.label (u.val.val (lam+q.val)))) h
  apply b.zero_iff.mp
  rw [Z.vanish_integral P c lam u _ hn]
  rfl

variable [Fintype (Q.wall lam q)]

include W N Top BG hd hu in
/-- All lifts work, including those which are virtual at regular parameters. -/
theorem measured (i : labels X c lam q) (h : Z.ideal (lam+q.val) u.val ≤ (X.obj i.val).M.ann)
    (x : Coh (U.product.system c.χ lam)) (e : x.val q = irrBasis J i.val) :
    (Z.integralBlock P c lam).Measured (V := Coh (U.product.system c.χ lam))
      (U.product.integralAction c lam) (Z.irreducible P c lam)
      u.val (Q.wall lam q).subtype x := by
  intro y hy
  by_cases hb : y ∈ R.integralGroup lam
  · by_cases hv : Disjoint (R.descents lam y) (Q.wall lam q : Set _)
    · exact Or.inl (U.lift_test c lam Z P q hd u hu i h x e ⟨y,hb⟩ hv hy)
    exact Or.inr (P.wall_mean c lam q (fun j ↦ (Y.simple j).1) _
      ((Z.killed P c lam q hd y).mpr hv))
  left
  change Z.integralTest P c lam U.product y x = 0
  rw [Z.off_block P c lam U.product y hb,LinearMap.zero_apply]

end RealProducts
end BMSZ.Counting.Continuation.AV
