import CombUnipotent.Howe.FullDescend
import CombUnipotent.Howe.PairedContraction
import CombUnipotent.Howe.Tower

/-!
# The universal map from the Hausdorff full lift

The joint bilinear map linearizes on the completed product. Its
invariance kills the closed span of the differences. This gives
a unique intertwiner on the actual full object of JAMS (3.16).
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory Theory.GoodCoinvariant Theory.InducedUnitary Symplectic
open QuotientDual BMSZ.Howe

attribute [local instance] Two.model_poly Tensor.uniform_scalar StarExact.full_smul StarExact.full_t2
  CompletedTensor.polynormable CompletedTensor.first_countable

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {U : Action A.G} {Y : Action S.G} [PolynormableSpace ℂ U.V]
  (b : P.howePair.Joint U Y) (hy : CasselmanWallach P.target (operators Y))

include hy in
theorem joint_descent :
    ∃! q : LiftSpace P.ω (operators U) →L[ℂ] Y.V,
      (∀ g v, q (full P.ω (operators U) g v) = operators Y g (q v)) ∧
      ∀ u w, q ((differences P.ω (operators U)).mkQ (pureTensor u w)) = b.B u w := by
  have := hy.poly
  have := hy.complete
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  let N := differences P.ω (operators U)
  have hmp : PolynormableSpace ℂ (Model P.dim) := Two.model_poly P.dim
  let B : U.V →ₗ[ℂ] Model P.dim →ₗ[ℂ] Y.V := b.B
  have hc : Continuous fun z : U.V × Model P.dim ↦ B z.1 z.2 := b.continuous
  obtain ⟨L,hL⟩ := OpenCell.Induction.extend B hc
  have hi (g : A.G) : L.comp (P.diagonalSource (operators U) g) = L := by
    apply CompletedTensor.ext
    intro u w
    rw [ContinuousLinearMap.comp_apply,diagonal_pure,hL,hL]
    exact (b.equivariant 1 g u w).trans (by rw [map_one]; rfl)
  have hn : N ≤ L.toLinearMap.ker := StarExact.relations_le_ker
    (P.diagonalSource (operators U)) _ L.isClosed_ker (fun g z ↦ DFunLike.congr_fun (hi g) z)
  let q := N.liftQL L hn
  have ht (g : S.G) :
      L.comp ((Symplectic.target P.ω).onTensor U.V g) = (operators Y g).comp L := by
    apply CompletedTensor.ext
    intro u w
    rw [ContinuousLinearMap.comp_apply,Positive.Target.onTensor_pure,
      ContinuousLinearMap.comp_apply,hL,hL]
    exact b.target_act g u w
  refine ⟨q,⟨?_,hL⟩,?_⟩
  · intro g v
    obtain ⟨z,rfl⟩ := N.mkQ_surjective v
    exact DFunLike.congr_fun (ht g) z
  rintro f ⟨_,hf⟩
  have he : f.comp N.mkQL = L :=
    CompletedTensor.ext _ _ (fun u w ↦ (hf u w).trans (hL u w).symm)
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨z,rfl⟩ := N.mkQ_surjective v
  exact DFunLike.congr_fun he z

include hy in
theorem joint_open_quotient (hu : CasselmanWallach P.source (operators U))
    (sy : Y.Simple) (hb : b.Nonzero) :
    (P.fullObject (operators U)).Quotient Y := by
  obtain ⟨q,⟨he,hq⟩,_⟩ := joint_descent b hy
  have a := P.full_casselmanWallach hu
  have hc := closed_image P.target a.toSmoothModerate hy q he
  have hr : LinearMap.range q.toLinearMap = ⊤ := b.spans hb sy hc (fun u w ↦
    ⟨(differences P.ω (operators U)).mkQ (pureTensor u w),hq u w⟩)
  have ht : Function.Surjective q := LinearMap.range_eq_top.mp hr
  refine ⟨q,he,ht,?_⟩
  let : UniformSpace (LiftSpace P.ω (operators U)) := IsTopologicalAddGroup.rightUniformSpace _
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (LiftSpace P.ω (operators U)) := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  have hp : PolynormableSpace ℂ (LiftSpace P.ω (operators U)) := a.poly
  have hcount : FirstCountableTopology (LiftSpace P.ω (operators U)) := a.count
  have hcomplete : CompleteSpace (LiftSpace P.ω (operators U)) := a.complete
  have := hy.complete
  have := hy.count
  have := OpenCell.frechet_baire Y.V
  exact OpenCell.open_of_surjective q ht

theorem quotient_iff_related (P : SchrödingerPair S A)
    (hu : CasselmanWallach P.source (operators U)) (su : U.Simple)
    (hy : CasselmanWallach P.target (operators Y)) (sy : Y.Simple) :
    (P.fullObject (operators U)).Quotient Y ↔ P.howePair.Related U Y := by
  constructor
  · intro q
    have c : (GoodTower.diagonal U P.howePair.W).Coinvariants (P.fullObject (operators U)) :=
      P.full_coinvariants (operators U)
    obtain ⟨j⟩ := Pair.open_joint_of_quotient (P := P.howePair) (X := U) c q
    exact ⟨hu,su,hy,sy,j.restrict,j.nonzero sy⟩
  rintro ⟨_,_,_,_,v,hv⟩
  exact joint_open_quotient v hy hu sy hv

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
