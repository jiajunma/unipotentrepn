import CombUnipotent.Howe.SobolevRecurrence
import CombUnipotent.Analysis.ThetaDerived

/-!
# The real trace Casimir on the smooth representation

Use the compact and noncompact axes for the same trace form.
The tensor transfer identity gives centrality, hence an algebraic
relation on the whole Casselman–Wallach action.
-/

noncomputable section
namespace BMSZ.Howe.Sobolev
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open scoped Classical InnerProductSpace ComplexConjugate
open Theta

variable {S : ClassicalGroup} (d : S.CoverData) (A : CartanAxes S.space S.sig)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [PolynormableSpace ℂ E] [SeparatingDual ℂ E]
  {π : S.G →* (E →L[ℂ] E)} (w : WeakAction (S := S) π)

def casimir : Module.End ℂ E :=
  (∑ i, derived d w (A.a i) * derived d w (A.a i)) -
    (∑ j, derived d w (A.p j) * derived d w (A.p j))

theorem casimir_apply (x : E) :
    casimir d A w x =
      (∑ i, derived d w (A.a i) (derived d w (A.a i) x)) -
      (∑ j, derived d w (A.p j) (derived d w (A.p j) x)) := by
  simp only [casimir,LinearMap.sub_apply,LinearMap.sum_apply,mul_apply_eq_comp]

theorem casimir_continuous : Continuous (casimir d A w) := by
  have h (X : real S.space) : Continuous fun x ↦ derived d w X (derived d w X x) :=
    (WeakAction.operator d w (toTangent S X)).continuous.comp
      (WeakAction.operator d w (toTangent S X)).continuous
  change Continuous (fun x ↦ casimir d A w x)
  simp only [casimir_apply]
  exact (continuous_finsetSum _ fun i _ ↦ h (A.a i)).sub
    (continuous_finsetSum _ fun j _ ↦ h (A.p j))

theorem casimir_central (g : S.G) : Commute (casimir d A w) (π g).toLinearMap := by
  let a := S.native.cover.proj g
  let D := derived d w
  let u := (π g).toLinearMap
  have h (X) : D (adjointOp S.matrix a X) * u = u * D X := derived_conjugate d w g X
  have hi (X) : u * D (adjointOp S.matrix a⁻¹ X) = D X * u := by
    rw [← h,adjointOp_cancel]
  let B := LinearMap.mk₂ ℝ (fun X Y : real S.space ↦ D X * u * D Y)
    (fun X Y Z ↦ by rw [map_add,add_mul,add_mul])
    (fun t X Y ↦ by rw [map_smul,smul_mul_assoc,smul_mul_assoc])
    (fun X Y Z ↦ by rw [map_add,mul_add])
    (fun t X Y ↦ by rw [map_smul,mul_smul_comm])
  have e := A.transfer S.matrix a B
  change (∑ i, D (adjointOp S.matrix a (A.a i)) * u * D (A.a i)) -
      (∑ j, D (adjointOp S.matrix a (A.p j)) * u * D (A.p j)) =
    (∑ i, D (A.a i) * u * D (adjointOp S.matrix a⁻¹ (A.a i))) -
      (∑ j, D (A.p j) * u * D (adjointOp S.matrix a⁻¹ (A.p j))) at e
  simp only [h,mul_assoc,hi] at e
  show casimir d A w * u = u * casimir d A w
  simpa only [casimir,sub_mul,mul_sub,Finset.sum_mul,Finset.mul_sum,mul_assoc,D] using e.symm

theorem casimir_polynomial (a : CasselmanWallach d π) :
    ∃ p : Polynomial ℂ, p.Monic ∧ Polynomial.aeval (casimir d A w) p = 0 :=
  Scale.central_polynomial a (casimir_continuous d A w) (casimir_central d A w)

end BMSZ.Howe.Sobolev
