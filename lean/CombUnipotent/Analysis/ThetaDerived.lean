import CombUnipotent.Analysis.ThetaDefining
import CombUnipotent.Analysis.ThetaCriterion
import CombUnipotent.Analysis.ThetaFiltration

/-! # The derived action on the trace tensor -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Theta

open BMSZ.Analysis.SectionTen.Moment QuotientDual HarishChandra StarExact.Decay
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open BMSZ.Analysis.Polar.Lie BMSZ.Analysis.OpenCell.Compact
open scoped Classical Matrix.Norms.Operator

variable {S : ClassicalGroup} (d : S.CoverData) (A : CartanAxes S.space S.sig)

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [SeparatingDual ℂ E]
  {π : S.G →* (E →L[ℂ] E)} (w : WeakAction (S := S) π)

def derived : real S.space →ₗ[ℝ] Module.End ℂ E where
  toFun X := (WeakAction.operator d w (toTangent S X)).toLinearMap
  map_add' X Y := congrArg ContinuousLinearMap.toLinearMap
    (map_add ((WeakAction.differential d w).comp (toTangent S)) X Y)
  map_smul' t X := congrArg ContinuousLinearMap.toLinearMap
    (map_smul ((WeakAction.differential d w).comp (toTangent S)) t X)

theorem compact_derivative (i : CompactIndex S.space) (x : E) (L : E →L[ℂ] ℂ) :
    HasDerivAt (fun t ↦ L (π (compactLine d A i t).val x)) (L (derived d w (A.a i) x)) 0 :=
  WeakAction.operator_test d w _ x L

theorem tangent_adjoint (g : S.G) (X : real S.space) :
    toTangent S (adjointOp S.matrix (S.native.cover.proj g) X) =
      adjointMotion d g (toTangent S X) := by
  apply Subtype.ext
  change matrices S.space (op S.matrix (S.native.cover.proj g) * X.val *
    op S.matrix (S.native.cover.proj g)⁻¹) = _
  rw [map_mul,map_mul,← map_inv]
  rfl

theorem derived_conjugate (g : S.G) (X : real S.space) :
    derived d w (adjointOp S.matrix (S.native.cover.proj g) X) * (π g).toLinearMap =
      (π g).toLinearMap * derived d w X := by
  apply LinearMap.ext
  intro x
  change WeakAction.operator d w (toTangent S (adjointOp S.matrix (S.native.cover.proj g) X))
    (π g x) = π g (WeakAction.operator d w (toTangent S X) x)
  rw [tangent_adjoint d,WeakAction.conjugate]

theorem derived_laplace (k : S.native.K) :
    Commute (laplace fun i ↦ derived d w (A.a i)) (HarishChandra.action S.native.K.subtype π k) :=
  A.laplace_commutes S.matrix (derived d w) ⟨S.native.cover.proj k.val,k.prop⟩ _
    (derived_conjugate d w k.val)

theorem derived_tensor (g : S.G) :
    Commute (A.tensor (derived d w))
      (homAction (defining S) (HarishChandra.action (MonoidHom.id S.G) π) g) := by
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro v
  have h := A.tensor_equivariant S.matrix (derived d w) (S.native.cover.proj g)
    (π g).toLinearMap (derived_conjugate d w g) f v
  rw [← map_inv] at h
  exact h

theorem derived_continuous : Pointwise (A.tensor (derived d w)) := by
  intro f hf v
  simp only [CartanAxes.tensor_apply]
  have h (X : real S.space) : Continuous (fun x ↦ derived d w X (f x (X.val v))) :=
    (WeakAction.operator d w (toTangent S X)).continuous.comp (hf _)
  exact (continuous_finsetSum _ fun i _ ↦ h (A.a i)).sub
    (continuous_finsetSum _ fun j _ ↦ h (A.p j))

variable [T2Space E]

theorem derived_mem (M : Parts (π := π) S.native.K.subtype (derivative d w))
    (X : real S.space) {x : E} (hx : x ∈ M.val) : derived d w X x ∈ M.val := by
  let r := HarishChandra.action S.native.K.subtype π
  let W := HarishChandra.orbit r x
  have hw : FiniteDimensional ℂ W := M.prop.1 hx
  have hwm : W ≤ M.val := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact M.prop.2.1 k x hx
  have h : rise (derivative d w).act W ≤ M.val := by
    refine rise_le hwm ?_
    intro z y hy
    rw [Differential.act_apply]
    exact M.val.sum_mem fun i _ ↦ M.val.smul_mem _ (M.prop.2.2 i y (hwm hy))
  exact h (tangent_operator d w (toTangent S X) (orbit_stable r x) hw (self_mem_orbit r x))

theorem tensor_respects (M : Parts (π := π) S.native.K.subtype (derivative d w))
    (f : S.V →ₗ[ℂ] E) (hf : f ∈ maps S.V M.val) :
    A.tensor (derived d w) f ∈ maps S.V M.val := by
  apply mem_maps.mpr
  intro v
  rw [CartanAxes.tensor_apply]
  exact M.val.sub_mem
    (M.val.sum_mem fun i _ ↦ derived_mem d w M (A.a i) (mem_maps.mp hf _))
    (M.val.sum_mem fun j _ ↦ derived_mem d w M (A.p j) (mem_maps.mp hf _))

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Theta
