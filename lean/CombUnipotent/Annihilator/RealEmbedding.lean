import CombUnipotent.Annihilator.RealTests

/-!
# The coherent embedding of Counting 4.10

The subgroup acting here is exactly the integral Weyl group.
The number of copies can be taken to be the number of simple pairs
in a regular block. Neither the Cartan functor nor Osborne injectivity
is required for this implication.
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

/-- The double cell span is indexed by simultaneous left and right reachability. -/
def doubleSet (k : R.weyl) : Set R.weyl :=
  Wall.right (W := Coh (P.system c.χ lam)) (Z.basis P c lam).action
    (Standards.rightAction P c lam) (Z.irreducible P c lam) k

/-- The selection in (4.8). The whole attached left cell must lie in
the two-sided span of the given double cell. -/
def selected (X : RealLabels S J) (k : R.weyl) : Set (labels X c lam q) :=
  {i | matchedCell c lam Z P q hr hd i ⊆ doubleSet c lam Z P k}

omit W Top BG B₀ in
theorem selected_eq (k : R.weyl) :
    selected c lam Z P q hr hd X k =
      matchIndex (X := X) c lam Z P q hr hd ⁻¹' doubleSet c lam Z P k := by
  ext i
  constructor
  · intro h
    exact h (show matchIndex c lam Z P q hr hd i ∈ matchedCell c lam Z P q hr hd i from
      ⟨.refl,.refl⟩)
  · intro h u hu
    exact Relation.ReflTransGen.trans h (left_both hu.1)

/-- The basal subspace of the actual coherent representation. -/
def doubleSpan (k : R.weyl) : Submodule ℂ (Coh (U.product.system c.χ lam)) :=
  basal (V := Coh (U.product.system c.χ lam)) (U.regularBasis c lam Z P q hr) (selected c lam Z P q hr hd X k)

include W Top BG in
theorem lemma_4_8 (k : R.weyl) (g : R.integralGroup lam) :
    ∀ x ∈ U.doubleSpan c lam Z P q hr hd k,
      U.product.integralAction c lam g x ∈ U.doubleSpan c lam Z P q hr hd k := by
  have := H.geometry.finite
  let : Fintype (R.integralGroup lam) := Fintype.ofFinite _
  rw [doubleSpan,selected_eq]
  exact (U.projectives c lam Z P q hr hd).lemma_4_8 k g

def doubleAction (k : R.weyl) :=
  (U.product.integralAction c lam).subrepresentation (U.doubleSpan c lam Z P q hr hd k)
    (U.lemma_4_8 c lam Z P q hr hd k)

/-- Proposition 4.10 in the original family spaces. -/
def prop_4_10 (h : FiniteReal X) (k : R.weyl) :=
  letI := H.geometry.finite
  letI : Fintype (R.integralGroup lam) := Fintype.ofFinite _
  letI := finite_labels c lam h q
  (U.projectives c lam Z P q hr hd).on_subspace k
    (U.doubleSpan c lam Z P q hr hd k) (U.lemma_4_8 c lam Z P q hr hd k)
    (congrArg (basal (V := Coh (U.product.system c.χ lam)) (U.regularBasis c lam Z P q hr))
      (selected_eq (X := X) c lam Z P q hr hd k))

/-- The underlying coefficient tuple separates even without finite blocks.
Finiteness in 4.10 bounds the number of copies. -/
theorem embedding [Fintype (R.integralGroup lam)] (k : R.weyl) :
    Function.Injective (fun x : U.doubleSpan c lam Z P q hr hd k ↦
      fun i : labels X c lam q ↦
        (Z.integralBlock P c lam).coefficient (V := Coh (U.product.system c.χ lam))
          (U.product.integralAction c lam) ((U.regularBasis c lam Z P q hr).coord i) x.val) := by
  intro x y hxy
  apply Subtype.ext
  apply (U.regularBasis c lam Z P q hr).repr.injective
  ext i
  let f := (U.regularBasis c lam Z P q hr).coord i
  let e := (Z.integralBlock P c lam).first_coefficient (V := Coh (U.product.system c.χ lam))
    (U.product.integralAction c lam) f
  exact (e x.val).symm.trans ((congrArg (Z.integralBlock P c lam).first
    (congrFun hxy i)).trans (e y.val))

include W Top BG in
theorem lemma_4_12 (i : labels X c lam q) :
    ∃! L : Set R.weyl, (∃ k, L = Z.doubleCell P c lam k) ∧
      ∀ j ∈ cell (V := Coh (U.product.system c.χ lam)) (U.product.integralAction c lam)
        (U.regularBasis c lam Z P q hr) i, matchedCell c lam Z P q hr hd j ⊆ L := by
  have := H.geometry.finite
  let : Fintype (R.integralGroup lam) := Fintype.ofFinite _
  exact (U.projectives c lam Z P q hr hd).lemma_4_12 i

end RealProducts
end BMSZ.Counting.Continuation.AV
