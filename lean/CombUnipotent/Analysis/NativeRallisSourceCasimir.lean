import CombUnipotent.Analysis.ThetaDerived
import CombUnipotent.Analysis.NativeRallisSourceCentral

/-! # The signed trace operator on the actual smooth source -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open Polar.Lie Theory.GoodOscillator Theory.GoodIntegral.Generation
open _root_.BMSZ.Analysis.Positive

variable {A : ClassicalGroup} (d : A.CoverData) (u : CartanAxes A.space A.sig)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [SeparatingDual ℂ E]
  {π : A.G →* (E →L[ℂ] E)} (w : WeakAction (S := A) π)

def infinitesimal (X : real A.space) : E →L[ℂ] E :=
  WeakAction.operator d w (toTangent A X)

def casimir : Module.End ℂ E :=
  (∑ i, Theta.derived d w (u.a i) * Theta.derived d w (u.a i)) -
    (∑ i, Theta.derived d w (u.p i) * Theta.derived d w (u.p i))

theorem casimir_apply (x : E) :
    casimir d u w x =
      (∑ i, infinitesimal d w (u.a i) (infinitesimal d w (u.a i) x)) -
      (∑ i, infinitesimal d w (u.p i) (infinitesimal d w (u.p i) x)) := by
  simp only [casimir,LinearMap.sub_apply,LinearMap.sum_apply]
  rfl

theorem casimir_continuous : Continuous (casimir d u w) := by
  change Continuous fun x ↦ casimir d u w x
  simp_rw [casimir_apply]
  exact (continuous_finsetSum _ fun _ _ ↦ ContinuousLinearMap.continuous _
    |>.comp (ContinuousLinearMap.continuous _)).sub
      (continuous_finsetSum _ fun _ _ ↦ ContinuousLinearMap.continuous _
        |>.comp (ContinuousLinearMap.continuous _))

theorem casimir_commutes (g : A.G) : Commute (casimir d u w) (π g).toLinearMap := by
  let D := Theta.derived d w
  let T := (π g).toLinearMap
  let z := A.native.cover.proj g
  have hu (X) : D (adjointOp A.matrix z X) * T = T * D X := Theta.derived_conjugate d w g X
  have hr (X) : T * D (adjointOp A.matrix z⁻¹ X) = D X * T := by
    rw [← hu,adjointOp_cancel]
  let F := LinearMap.mk₂ ℝ (fun X Y : real A.space ↦ D X * T * D Y)
    (fun X Y Z ↦ by rw [map_add,add_mul,add_mul])
    (fun t X Y ↦ by rw [map_smul,smul_mul_assoc,smul_mul_assoc])
    (fun X Y Z ↦ by rw [map_add,mul_add])
    (fun t X Y ↦ by rw [map_smul,mul_smul_comm])
  have h := u.transfer A.matrix z F
  change (∑ i, D (adjointOp A.matrix z (u.a i)) * T * D (u.a i)) -
    (∑ i, D (adjointOp A.matrix z (u.p i)) * T * D (u.p i)) =
    (∑ i, D (u.a i) * T * D (adjointOp A.matrix z⁻¹ (u.a i))) -
    (∑ i, D (u.p i) * T * D (adjointOp A.matrix z⁻¹ (u.p i))) at h
  simp only [hu,mul_assoc,hr] at h
  show casimir d u w * T = T * casimir d u w
  simpa only [casimir,sub_mul,mul_sub,Finset.sum_mul,Finset.mul_sum,mul_assoc] using h.symm

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
