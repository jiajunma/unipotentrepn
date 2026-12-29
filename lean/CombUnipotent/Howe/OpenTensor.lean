import CombUnipotent.Howe.PureRange
import CombUnipotent.Howe.PureInverse
import CombUnipotent.Howe.JointInverse

/-!
# Open surjections from joint quotient maps

A simple factor on the right suffices for surjectivity on the
completed tensor product. The left factor can be reducible or zero.
Apply the result to the lift of any surjective joint quotient.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory Theory.GoodCoinvariant Theory.InducedUnitary Symplectic
open QuotientDual BMSZ.Howe

attribute [local instance] Two.model_poly

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {X U : Action A.G} {Y : Action S.G} {J : Pairing X.V U.V}
  (a : Contragredient P.source (operators X) (operators U) J)
  (b : P.howePair.OpenJoint U Y) (hy : CasselmanWallach P.target (operators Y))

theorem tensor_open (hx : CasselmanWallach P.source (operators X)) (sx : X.Simple)
    (f : P.howePair.W.V →L[ℂ] (tensor Y X).V) (hf : P.howePair.W.Intertwines (tensor Y X) f)
    (hb : ∀ u, ∃ K, ∀ w, b.restrict.B u w = (pairedSlices hx hy hf).B K w) :
    Function.Surjective f ∧ IsOpenMap f := by
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  have := hx.poly
  have := hx.count
  have := hx.complete
  have := hy.poly
  have := hy.count
  have := hy.complete
  let t : Model P.dim →L[ℂ] CompletedTensor Y.V X.V := f
  have h : ∀ y x, ∃ w, t w = pureTensor y x := pure_range hx hy hf sx b hb
  exact Tensor.pure_open t h

include a in
theorem open_tensor (sx : X.Simple) (su : U.Simple) :
    ∃! f : P.howePair.W.V →L[ℂ] (tensor Y X).V,
      P.howePair.W.Intertwines (tensor Y X) f ∧ Function.Surjective f ∧ IsOpenMap f ∧
      ∀ w u, dualSlice (P := P) a hy u (f w) = b.restrict.B u w := by
  have := su.1
  obtain ⟨u,hu⟩ := exists_ne (0 : U.V)
  obtain ⟨q,_,hq,ho⟩ := open_coefficient b su hy hu
  obtain ⟨f,hf⟩ := joint_lift_of_open a b.restrict hy q hq ho
  have he := lift_equivariant a hy b.restrict f hf
  obtain ⟨hs,ht⟩ := tensor_open b hy a.left sx f he fun v ↦
    ⟨Tensor.dual J a.pairing.continuous v,fun w ↦ (hf w v).symm⟩
  refine ⟨f,⟨he,hs,ht,hf⟩,?_⟩
  rintro g ⟨_,_,_,hg⟩
  exact ContinuousLinearMap.ext fun w ↦ dualSlice_separates (P := P) a hy _ _
    (fun v ↦ (hg w v).trans (hf w v).symm)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
