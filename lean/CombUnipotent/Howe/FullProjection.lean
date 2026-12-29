import CombUnipotent.Howe.JointDescent
import CombUnipotent.Howe.JointScalar

/-!
# Canonical joint projection and oscillator maps for the source

Keep the quotient map on the nose so that its values can be used to
normalize the tensor comparison. The common kernel on the oscillator
is defined solely by the source action.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory Theory.GoodCoinvariant Theory.InducedUnitary Symplectic
open QuotientDual BMSZ.Howe

attribute [local instance] Two.model_poly CompletedTensor.polynormable

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)
  (X U : Action A.G)

def sourceMaps : Submodule ℂ (Model P.dim →L[ℂ] X.V) where
  carrier := {T | ∀ g w, T (P.sourceOperators g w) = operators X g (T w)}
  zero_mem' := by
    intro g w
    exact (map_zero (operators X g)).symm
  add_mem' := by
    intro T R ht hr g w
    change T (P.sourceOperators g w) + R (P.sourceOperators g w) = operators X g (T w + R w)
    rw [ht,hr,map_add]
  smul_mem' := by
    intro c T ht g w
    change c • T (P.sourceOperators g w) = operators X g (c • T w)
    rw [ht,map_smul]

def sourceKernel : Submodule ℂ (Model P.dim) :=
  ⨅ T : P.sourceMaps X, T.val.ker

theorem mem_sourceKernel (w : Model P.dim) :
    w ∈ P.sourceKernel X ↔ ∀ T : P.sourceMaps X, T.val w = 0 :=
  Submodule.mem_iInf (fun T : P.sourceMaps X ↦ T.val.ker)

theorem sourceKernel_closed : IsClosed (P.sourceKernel X : Set (Model P.dim)) := by
  have he : (P.sourceKernel X : Set (Model P.dim)) =
      ⋂ T : P.sourceMaps X, {w | T.val w = 0} := by
    ext w
    simp only [SetLike.mem_coe,mem_sourceKernel,Set.mem_iInter,Set.mem_ofPred_eq]
  rw [he]
  exact isClosed_iInter fun T ↦ T.val.isClosed_ker

variable [PolynormableSpace ℂ U.V]

def fullProjection : P.howePair.OpenJoint U (P.fullObject (operators U)) where
  map := (differences P.ω (operators U)).mkQL
  onto := (differences P.ω (operators U)).mkQ_surjective
  openMap := (differences P.ω (operators U)).isOpenMap_mkQ
  equivariant g h u w := by
    let N := differences P.ω (operators U)
    have he : P.howePair.W.act (g,h) w =
        P.howePair.W.act (1,h) (P.howePair.W.act (g,1) w) := by
      rw [← mul_apply_eq_comp,← map_mul]
      simp
    rw [he]
    let v : Model P.dim := P.targetOperators g w
    have ha := P.fullClass_invariant (operators U) (show A.G from h) (pureTensor u v)
    erw [P.diagonal_pure] at ha
    change N.mkQ (pureTensor (U.act h u) (P.howePair.W.act (1,h) (P.howePair.W.act (g,1) w))) =
      N.mkQ ((Symplectic.target P.ω).onTensor U.V g (pureTensor u w))
    erw [Positive.Target.onTensor_pure]
    exact ha

theorem fullProjection_value (u : U.V) (w : Model P.dim) :
    (P.fullProjection U).restrict.B u w =
      (differences P.ω (operators U)).mkQ (pureTensor u w) := rfl

theorem fullProjection_cw (hu : CasselmanWallach P.source (operators U)) :
    CasselmanWallach P.target (operators (P.fullObject (operators U))) :=
  P.full_casselmanWallach hu

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
