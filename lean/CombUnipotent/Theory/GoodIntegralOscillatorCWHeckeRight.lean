import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedCanonicalRows
import CombUnipotent.Theory.GoodIntegralOscillatorCWHeckeRelation

/-! # Right translation of left compact-finite tests -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup
open MeasureTheory hiding average
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
open SiegelResidual

open WavefrontRow.Incidence.Germs.Column
namespace Ordinary

namespace Hecke

theorem right_order {f : R.G → ℂ} {n : ℕ}
    (h : Extension.order {d | Direction d} f n) (g : R.G) :
    Extension.order {d | Direction d} (fun x ↦ f (x*g⁻¹)) n := by
  induction n generalizing f with
  | zero => exact (show Continuous f from h).comp (continuous_id.mul continuous_const)
  | succ n ih =>
    rw [Extension.order] at h ⊢
    refine ⟨h.1.comp (continuous_id.mul continuous_const),fun d hd ↦ ?_⟩
    let e := fun t ↦ g * d t * g⁻¹
    change Direction d at hd
    have he : Direction e := by
      refine ⟨(continuous_const.mul hd.cont).mul continuous_const,?_,?_⟩
      · simp [e,hd.zero]
      intro s t
      simp [e,hd.add,mul_assoc]
    obtain ⟨u,hu,hv⟩ := h.2 e he
    refine ⟨_,ih hu,fun x ↦ ?_⟩
    simpa only [e,mul_assoc,inv_mul_cancel_left] using hv (x*g⁻¹)

theorem right_finite (f : tests R) (g : R.G) :
    FiniteOrbit R.native.K.subtype (Relation.Kernel.left R) (fun x ↦ f.val (x*g⁻¹)) := by
  let S := Submodule.span ℂ
    (Set.range fun k ↦ Relation.Kernel.left R (R.native.K.subtype k) f.val)
  have : FiniteDimensional ℂ S := f.prop.2
  let t : (R.G → ℂ) →ₗ[ℂ] (R.G → ℂ) :=
    ⟨⟨fun u x ↦ u (x*g⁻¹),fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  apply Submodule.finiteDimensional_of_le (S₂ := S.map t)
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  refine ⟨_,Submodule.subset_span (Set.mem_range_self k),?_⟩
  funext x
  exact congrArg f.val (mul_assoc _ _ _).symm

def right (f : tests R) (g : R.G) : tests R :=
  ⟨fun x ↦ f.val (x*g⁻¹),⟨f.prop.1.1.comp_homeomorph (Homeomorph.mulRight g⁻¹),
    fun n ↦ right_order (R := R) (f.prop.1.2 n) g⟩,right_finite f g⟩

theorem right_action (a : Admitted R A) (f : tests R) (g : R.G) :
    (evaluation a (right f g)).op = (evaluation a f).op.comp (operators A g) := by
  have := a.1.dual
  have : R.dg.IsMulRightInvariant := R.right
  apply ContinuousLinearMap.ext
  intro x
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  rw [Operator.value,ContinuousLinearMap.comp_apply,Operator.value]
  rw [← integral_mul_right_eq_self (μ := R.dg)
    (fun y ↦ (right f g).val y * L (A.act y x)) g]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y ↦ ?_
  change f.val (y*g*g⁻¹) * L (operators A (y*g) x) =
    f.val y * L (operators A y (operators A g x))
  rw [mul_inv_cancel_right,map_mul]
  rfl

end Hecke
end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
