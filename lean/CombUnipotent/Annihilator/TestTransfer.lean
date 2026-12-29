import CombUnipotent.Annihilator.RealPositive
import CombUnipotent.Annihilator.CellOrder

/-! # Vanishing transfer on simple specializations -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q}
    {I J : Type} {Y : HighestLabels B I} {A : SmoothGroup} {F : RealFormData A D}
    {S : RealSetting F} {X : RealLabels S J}


theorem Products.regular_zero {L : Type} {M : L → Fibre D.U}
    (U : Products T M) (c : Central R) (lam : B.Weight)
    [H : BMSZ.LocalAssumptions.RootAndCentre R]
    [C : BMSZ.LocalAssumptions.FiniteCharacters T]
    (live : ∀ i, Nontrivial (M i).V) {p : Q.Q} (hp : R.RegularWeight (lam+p.val))
    (x : Coh (U.system c.χ lam)) :
    x = 0 ↔ x.val p = 0 := by
  refine ⟨fun h ↦ by rw [h]; rfl,fun he ↦ ?_⟩
  apply U.injective c lam R.root_geometry H.centre.2 T.invariantCharacters C.orbits live p hp
  exact Subtype.ext he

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
    [Fintype (R.integralGroup lam)] {q : Q.Q}

include W N Top BG in
/-- Compare the two test vectors by evaluating at the same auxiliary point.
Only the real specialization at the input needs to be known. -/
theorem transfer_test (hd : R.DominantWeight (lam+q.val))
    (x : Coh (U.product.system c.χ lam)) (i : labels X c lam q)
    (hx : x.val q = irrBasis J i.val)
    (u : R.weyl) (hu : Disjoint (R.descents lam u) (Q.wall lam q : Set _))
    (ha : (X.obj i.val).M.ann = Z.ideal (lam+q.val) u)
    (v : R.integralGroup lam) (hv : Disjoint (R.descents lam v.val) (Q.wall lam q : Set _)) :
    Z.integralTest P c lam U.product v.val x = 0 ↔
      Z.integralTest P c lam P v.val (Z.irreducible P c lam u) = 0 := by
  have := R.root_geometry.finite
  obtain ⟨p,hr,hp,hsep⟩ := Q.auxiliary lam R.root_geometry q
  obtain ⟨s,hs⟩ := Points.exists_points Q lam q
  obtain ⟨E,h₁,h₂⟩ := BG.simultaneous lam q p s hs hd hr hp
  obtain ⟨a⟩ := Z.integral_value P c lam U.product hs hd hr hp hsep h₂
    (fun j ↦ (X.simple j).1) i.val i.prop x hx v hv
  obtain ⟨b⟩ := Z.high_value P c lam hs hd hr hp hsep h₁ u hu v hv
  rw [U.product.regular_zero c lam (fun j ↦ (X.simple j).1) hr,
    P.regular_zero c lam (fun j ↦ (Y.simple j).1) hr]
  exact a.transfer b ha

include W N Top BG in
theorem regular_transfer (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val))
    (x : Coh (U.product.system c.χ lam)) (i : labels X c lam q)
    (hx : x.val q = irrBasis J i.val) (u : R.weyl)
    (ha : (X.obj i.val).M.ann = Z.ideal (lam+q.val) u) (y : R.weyl) :
    Z.integralTest P c lam U.product y x = 0 ↔
      Z.integralTest P c lam P y (Z.irreducible P c lam u) = 0 := by
  by_cases h : y ∈ R.integralGroup lam
  · exact U.transfer_test c lam Z P hd x i hx u (Z.live_regular lam q hr hd u)
      ha ⟨y,h⟩ (Z.live_regular lam q hr hd y)
  rw [Z.off_block P c lam U.product y h,Z.off_block P c lam P y h]
  simp

variable [B₀ : BMSZ.LocalAssumptions.FunctorTest Z P U c]

include W N Top BG in
/-- Positivity of a test in the real regular basis follows from
positivity at a separating output and the change of basis. -/
theorem positive_test (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val))
    (y : R.weyl) (i : labels X c lam q) :
    Genuine (U.regularBasis c lam Z P q hr)
      (Z.integralTest P c lam U.product y (U.regularBasis c lam Z P q hr i)) := by
  by_cases hy : y ∈ R.integralGroup lam
  · have := R.root_geometry.finite
    obtain ⟨p,hp,hdp,sep⟩ := Q.auxiliary lam R.root_geometry q
    obtain ⟨s,hs⟩ := Points.exists_points Q lam q
    obtain ⟨E,_,he⟩ := BG.simultaneous lam q p s hs hd hp hdp
    obtain ⟨t⟩ := Z.integral_value P c lam U.product hs hd hp hdp sep he
      (fun j ↦ (X.simple j).1) i.val i.prop _ (U.basis_value c lam Z P q hr i)
      ⟨y,hy⟩ (Z.live_regular lam q hr hd y)
    rw [← U.genuine_at]
    exact U.positive c lam Z P hp hdp hr hd _ ⟨t.factors,t.formula⟩
  rw [Z.off_block P c lam U.product y hy,LinearMap.zero_apply]
  exact Genuine.zero

end RealProducts
end BMSZ.Counting.Continuation.AV
