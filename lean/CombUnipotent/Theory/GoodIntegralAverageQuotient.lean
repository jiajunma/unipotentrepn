import CombUnipotent.Theory.GoodIntegralAverageAction

/-! # Construction of the Fréchet scalar induction as a quotient -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Filter Topology Metric BoundedContinuousFunction
open scoped Classical ContDiff

namespace Directional.Schwartz

variable {X P G V A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace P] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {B : G →* A} {u : V → G} {w a : X → P → G}
open MeasureTheory
variable {J T L D F S : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] {q : J → T → G}
  [AddCommGroup L] [Module ℂ L] [UniformSpace L]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  [Group S] [MeasurableSpace S] {ds : Measure S} {θ : S → ℂ}
  {M : G →* (D →L[ℝ] D)} {η : S →* G} {v : F → G → ℂ} {e : G → L →L[ℂ] ℂ}
  [TopologicalSpace S] [OpensMeasurableSpace S] [MeasurableMul S]
  [FiniteDimensional ℝ D] [ds.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts ds]
  [SFinite ds] [IsUniformAddGroup L] [FirstCountableTopology L] [CompleteSpace L]
  (h : Full (size M) e) (hp : IsProperMap (graph M)) (he : IsProperMap η)
  (ht : Polynomial M η θ) (htc : Continuous θ)

/-- The scalar induction represented by group functions, carrying its
quotient topology and right translation on point values. -/
structure ScalarImage (M : G →* (D →L[ℝ] D)) (η : S →* G) (ds : Measure S)
    (θ : S → ℂ) (q : J → T → G) (e : G → L →L[ℂ] ℂ) where
  F : Type
  [add : AddCommGroup F]
  [moduleF : Module ℂ F]
  [uniform : UniformSpace F]
  [groupF : IsUniformAddGroup F]
  [convex : PolynormableSpace ℂ F]
  [first : FirstCountableTopology F]
  [t2 : T2Space F]
  [complete : CompleteSpace F]
  value : F →L[ℂ] G → ℂ
  source : Packing.Source L M η ds θ q value
  sample : source.sample = e
  action : G →* (F →L[ℂ] F)
  right : ∀ g f y, value (action g f) y = value f (y*g)

attribute [instance] ScalarImage.add ScalarImage.moduleF ScalarImage.uniform
  ScalarImage.groupF ScalarImage.convex ScalarImage.first ScalarImage.t2 ScalarImage.complete

include h hp he ht htc in
theorem Full.image (hu : Extension.Product {d | Direction d} u)
    (c : Extension.MatrixFrame B u) (hc : Continuous B) (hq : Covers q u) :
    Nonempty (ScalarImage M η ds θ q e) := by
  let : PolynormableSpace ℂ L := h.locally_convex
  obtain ⟨A,hA⟩ := h.average_values (ds := ds) hp he ht htc
  let N := A.toLinearMap.ker
  have : IsClosed (N : Set L) := A.isClosed_ker
  let : UniformSpace (L ⧸ N) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (L ⧸ N) := isUniformAddGroup_of_addCommGroup
  have : T2Space (L ⧸ N) := by infer_instance
  have : CompleteSpace (L ⧸ N) := QuotientAddGroup.completeSpace_right L N.toAddSubgroup
  have := QuotientDual.first_quotient N
  have := QuotientDual.polynormable_quotient N
  let j := A.toLinearMap.quotKerEquivRange
  let v : (L ⧸ N) →ₗ[ℂ] G → ℂ := A.toLinearMap.range.subtype.comp j.toLinearMap
  have hv (a : L) : v (N.mkQ a) = A a := A.toLinearMap.quotKerEquivRange_apply_mk a
  have hi : Function.Injective v := Subtype.val_injective.comp j.injective
  have hcv : Continuous v := N.isQuotientMap_mkQ.continuous_iff.mpr
    (A.continuous.congr fun a ↦ (hv a).symm)
  let V : (L ⧸ N) →L[ℂ] G → ℂ := ⟨v,hcv⟩
  let Z : Packing.Source L M η ds θ q V :=
    h.source hp hu c hc hq N.mkQL N.mkQ_surjective
      (fun a y ↦ (congrFun (hv a) y).trans (hA a y)) hi
  obtain ⟨R,hR⟩ := h.action V Z rfl
  exact ⟨{ F := L ⧸ N, value := V, source := Z, sample := rfl, action := R, right := hR }⟩

end Directional.Schwartz

end BMSZ.Theory.GoodIntegral
