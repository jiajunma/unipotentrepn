import CombUnipotent.Theory.SectionTwistEquiv

/-! # Transport a Levi fibre on a completed tensor product with the GL factor fixed -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.QuotientDual Analysis.OpenCell Filter Topology
open InducedUnitary MeasureTheory

namespace SmoothInduction
variable {G H M L : Type} [Group G] [Group H] [Group M] [Group L]
open Analysis (CompletedTensor pureTensor)
variable (B : Action M) {X : Action H} {W : Action L}

def onSecond (e : X.V ≃L[ℂ] W.V) : (tensor B X).V ≃L[ℂ] (tensor B W).V :=
  CompletedTensor.congr (ContinuousLinearEquiv.refl ℂ B.V) e

theorem onSecond_pure (e : X.V ≃L[ℂ] W.V) (b : B.V) (x : X.V) :
    onSecond B e (pureTensor b x) = pureTensor b (e x) :=
  CompletedTensor.congr_pure _ _ _ _

theorem onSecond_action (e : X.V ≃L[ℂ] W.V) (b : M) (g : H) (l : L) (c : ℂ)
    (h : ∀ x, e (c • X.act g x) = W.act l (e x)) (v : (tensor B X).V) :
    onSecond B e (c • (tensor B X).act (b,g) v) =
      (tensor B W).act (b,l) (onSecond B e v) := by
  refine CompletedTensor.induct (P := fun v ↦
    onSecond B e (c • (tensor B X).act (b,g) v) =
      (tensor B W).act (b,l) (onSecond B e v)) v ?_ ?_ ?_
  · exact isClosed_eq ((onSecond B e).continuous.comp
      ((continuous_const_smul c).comp ((tensor B X).cont (b,g))))
      (((tensor B W).cont _).comp (onSecond B e).continuous)
  · intro a x
    rw [tensor_pure,onSecond_pure,tensor_pure]
    change onSecond B e (c • CompletedTensor.pure (B.act b a) (X.act g x)) =
      pureTensor (B.act b a) (W.act l (e x))
    rw [← map_smul (CompletedTensor.pure (B.act b a)),← h]
    exact onSecond_pure B e _ _
  · intro u v hu hv
    change (tensor B X).V at u v
    erw [map_add,smul_add,map_add,hu,hv,map_add,map_add]

end SmoothInduction

end BMSZ.Theory
