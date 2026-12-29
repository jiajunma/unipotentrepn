import CombUnipotent.Annihilator.MeasureLift

/-!
# Counting pairs killed by one primitive ideal

The bound applies even at a singular infinitesimal character.
For the JAMS use one takes a maximal primitive ideal, and keeps just
the factors of its highest weight span which have a wall invariant.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent Representation JInduction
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
    [B₀ : BMSZ.LocalAssumptions.FunctorTest Z P U c]
    (q : Q.Q) (hd : R.DominantWeight (lam+q.val))
    (u : R.integralGroup lam) (hu : Disjoint (R.descents lam u.val) (Q.wall lam q : Set _))

/-- Pairs in this block annihilated by an ideal L. -/
def over (X : RealLabels S J) (L : TwoSidedIdeal D.U) : Set J :=
  {i | i ∈ labels X c lam q ∧ L ≤ (X.obj i).M.ann}

omit H C V N Top BG W B₀ in
theorem finite_over (f : FiniteReal X) (L : TwoSidedIdeal D.U) :
    Finite (over c lam q X L) := by
  have : Finite (labels X c lam q) := (f.2.2 _).to_subtype
  exact Finite.of_injective (fun i : over c lam q X L ↦ (⟨i.val,i.prop.1⟩ : labels X c lam q))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun z : labels X c lam q ↦ z.val) h))

variable [Fintype (R.integralGroup lam)] [Fintype (Q.wall lam q)]
    {K : Type} [Fintype K] (E : Resolution (R.integralGroup lam) K)

/-- Constituents of the two-sided span in the full highest weight coherent space. -/
def factors (k : R.weyl) : Set K :=
  highFactors (W := Coh (P.system c.χ lam)) E (Z.basis P c lam).action
    (Standards.rightAction P c lam) (Z.irreducible P c lam) k

include Top BG W B₀ hd hu in
theorem measured_exists (L : TwoSidedIdeal D.U) (h : Z.ideal (lam+q.val) u.val ≤ L)
    (i : over c lam q X L) :
    ∃ x, U.product.evalAt c lam q x = irrBasis J i.val ∧
      (Z.integralBlock P c lam).Measured (V := Coh (U.product.system c.χ lam))
        (U.product.integralAction c lam) (Z.irreducible P c lam)
        u.val (Q.wall lam q).subtype x := by
  obtain ⟨x,hx⟩ := (U.theorem_4_1 c lam Z P q).1 ⟨irrBasis J i.val,basic _ i.prop.1⟩
  have e : x.val q = irrBasis J i.val := congrArg Subtype.val hx
  exact ⟨x,e,U.measured c lam Z P q hd u hu ⟨i.val,i.prop.1⟩ (h.trans i.prop.2) x e⟩

include Top BG W B₀ hd hu in
theorem weighted_upper (f : FiniteReal X) (L : TwoSidedIdeal D.U)
    (h : Z.ideal (lam+q.val) u.val ≤ L) (A' : K → Prop)
    (hs : Verma.Admissible (W := Coh (P.system c.χ lam)) (Z.basis P c lam).action
      (Standards.rightAction P c lam) (Z.irreducible P c lam) u.val
      (Q.wall lam q).subtype E A') :
    Nat.card (over c lam q X L) ≤
      weightedSum (V := Coh (U.product.system c.χ lam)) (U.product.integralAction c lam)
        (Q.wall lam q).subtype E A' := by
  have bound := (Z.integralBlock P c lam).with_lifts
    (W := Coh (P.system c.χ lam)) (V := Coh (U.product.system c.χ lam))
    (Z := KGroup J) (I := over c lam q X L) (K := R.weyl)
    (G := R.integralGroup lam) (B := Q.wall lam q) (H := R.weyl)
    (σ := (Z.basis P c lam).action) (τ := Standards.rightAction P c lam)
    (U.product.integralAction c lam) (Z.irreducible P c lam) u.val
    (finite_over c lam q f L) H.geometry.finite (U.finite c lam f) (Q.wall lam q).subtype
    E A'
  exact bound hs (U.product.evalAt c lam q) (U.product.wall_fixed c lam q)
    (fun i : over c lam q X L ↦ irrBasis J i.val)
    ((irrBasis J).linearIndependent.comp (fun i : over c lam q X L ↦ i.val) Subtype.val_injective)
    (U.measured_exists c lam Z P q hd u hu L h)

include Top BG W B₀ hd in
/-- A version quantified over primitive ideals. This last corollary uses Duflo
and the transport of left cells. They can be avoided for a specified representative. -/
theorem primitive_upper [D₀ : BMSZ.LocalAssumptions.Duflo Z]
    [Tw : BMSZ.LocalAssumptions.Twisting Z] [Rm : BMSZ.LocalAssumptions.RootImages R]
    (f : FiniteReal X) (L : TwoSidedIdeal D.U) (h : PrimitiveAt (c.χ (lam+q.val)) L) :
    ∃ k : R.integralGroup lam, Disjoint (R.descents lam k.val) (Q.wall lam q : Set _) ∧
      Z.ideal (lam+q.val) k.val = L ∧ Nat.card (over c lam q X L) ≤
      weightedSum (V := Coh (U.product.system c.χ lam)) (U.product.integralAction c lam)
        (Q.wall lam q).subtype E (· ∈ factors c lam Z P E k.val) := by
  obtain ⟨k,hk,he⟩ := Z.integral_live P c lam q hd L h
  exact ⟨k,hk,he,U.weighted_upper c lam Z P q hd k hk E f L he.le _
    (fun _ hn _ ↦ hn)⟩

end RealProducts
end BMSZ.Counting.Continuation.AV
