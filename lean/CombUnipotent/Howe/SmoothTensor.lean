import CombUnipotent.Howe.SmoothTower

/-!
# Changing representatives in the completed tensor

The formula here specifies the comparison on every tensor class.
An abstract isomorphism of the two residual actions would not by
itself identify the two projections.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (CompletedTensor pureTensor Model)
open Analysis.Symplectic Theory.GoodCoinvariant
open Analysis.OpenCell (quotient_exact)

variable {S A : ClassicalGroup} (Q : SchrödingerPair S A)
  {X Y : Action A.G} {W F : Action (S.G × A.G)}

theorem tensor_action (m : Action.Match X Y) (i : Model Q.dim ≃L[ℂ] W.V)
    (hi : ∀ g h w, i ((Q.ω.atPoint (g,h)).op w) = W.act (g,h) (i w))
    (g h x w) :
    CompletedTensor.congr (equivalence m) i
      (pureTensor (X.act h x) ((Q.ω.atPoint (g,h)).op w)) =
    (diagonal Y W).act (g,h) (CompletedTensor.congr (equivalence m) i (pureTensor x w)) := by
  rw [CompletedTensor.congr_pure,CompletedTensor.congr_pure,intertwines,hi,GoodTower.pure]

theorem quotient_classes (X : Action A.G)
    (i : CompletedTensor X.V (Model Q.dim) ≃L[ℂ] F.V)
    (hi : ∀ g h x w, i (pureTensor (X.act h x) ((Q.ω.atPoint (g,h)).op w)) =
      F.act (g,h) (i (pureTensor x w))) :
    ∃ e : LiftSpace Q.ω (operators X) ≃L[ℂ] (quotient F).V,
      (∀ z, e ((differences Q.ω (operators X)).mkQ z) =
        (Analysis.relations (right F)).mkQ (i z)) ∧
      ∀ g x, e (full Q.ω (operators X) g x) = (quotient F).act g (e x) := by
  let N := differences Q.ω (operators X)
  let M := Analysis.relations (right F)
  have h : N = (M.mkQL.comp i.toContinuousLinearMap).toLinearMap.ker := by
    have he := equiv_relations
      (fun k ↦ CompletedTensor.map (operators X k) (source Q.ω k)) (right F) i
      (fun k ↦ Q.tensor_presentation X F i hi 1 k)
    exact he.trans (Submodule.ext fun z ↦ (Submodule.Quotient.mk_eq_zero M).symm)
  obtain ⟨e,he⟩ := quotient_exact h (M.mkQ_surjective.comp i.surjective)
    (M.isOpenMap_mkQ.comp i.isOpenMap)
  refine ⟨e,he,?_⟩
  intro g x
  obtain ⟨z,rfl⟩ := N.mkQ_surjective x
  have ht := Q.tensor_presentation X F i hi g 1 z
  rw [map_one] at ht
  change e (N.mkQ (CompletedTensor.map (1 : X.V →L[ℂ] X.V)
    (Q.ω.atPoint (g,1)).op.toContinuousLinearMap z)) = _
  exact (he _).trans ((congrArg M.mkQ ht).trans
    (congrArg ((quotient F).act g) (he z).symm))

end BMSZ.Howe.SmoothTower
