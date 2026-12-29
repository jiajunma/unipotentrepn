import CombUnipotent.Analysis.ThetaTraceTransfer
import CombUnipotent.Analysis.ThetaTensorBounds

/-! # The invariant trace tensor on Hom spaces and its compact part -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie

open ClassicalSpace RootDensity LinearMap Finset
open scoped Classical ComplexConjugate

variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {R : Signature}

open BMSZ.Analysis.SectionTen.HarishChandra

variable {G E : Type} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)
  [AddCommGroup E] [Module ℂ E]

theorem adjointOp_cancel (g : G) (x : real C) : adjointOp M g (adjointOp M g⁻¹ x) = x := by
  apply Subtype.ext
  change op M g * (op M g⁻¹ * x.val * op M g⁻¹⁻¹) * op M g⁻¹ = x.val
  rw [inv_inv,← mul_assoc,← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul,
    mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

namespace CartanAxes

variable (d : CartanAxes C R) (D : real C →ₗ[ℝ] Module.End ℂ E)

theorem laplace_commutes (k : M.compact) (u : Module.End ℂ E)
    (hu : ∀ X, D (adjointOp M k.val X) * u = u * D X) :
    Commute (laplace (fun i ↦ D (d.a i))) u := by
  have hr (X) : u * D (adjointOp M k.val⁻¹ X) = D X * u := by
    rw [← hu,adjointOp_cancel]
  let F := LinearMap.mk₂ ℝ (fun X Y : real C ↦ D X * u * D Y)
    (fun X Y Z ↦ by rw [map_add,add_mul,add_mul])
    (fun t X Y ↦ by rw [map_smul,smul_mul_assoc,smul_mul_assoc])
    (fun X Y Z ↦ by rw [map_add,mul_add])
    (fun t X Y ↦ by rw [map_smul,mul_smul_comm])
  have h := d.transfer_compact M k F
  change (∑ i, D (adjointOp M k.val (d.a i)) * u * D (d.a i)) =
    (∑ i, D (d.a i) * u * D (adjointOp M k.val⁻¹ (d.a i))) at h
  simp only [hu,mul_assoc,hr] at h
  show laplace _ * u = u * laplace _
  simpa only [laplace,neg_mul,mul_neg,sum_mul,mul_sum,mul_assoc] using congrArg Neg.neg h.symm

def tensor : Module.End ℂ (V →ₗ[ℂ] E) :=
  SectionTen.HarishChandra.mixed (fun i ↦ (d.a i).val) (fun i ↦ D (d.a i)) -
    SectionTen.HarishChandra.mixed (fun j ↦ (d.p j).val) (fun j ↦ D (d.p j))

theorem tensor_apply (f : V →ₗ[ℂ] E) (v : V) :
    d.tensor D f v = (∑ i, D (d.a i) (f ((d.a i).val v))) -
      (∑ j, D (d.p j) (f ((d.p j).val v))) := by
  simp only [tensor,LinearMap.sub_apply,mixed_apply]

theorem tensor_equivariant (g : G) (u : Module.End ℂ E)
    (hu : ∀ X, D (adjointOp M g X) * u = u * D X) (f : V →ₗ[ℂ] E) (v : V) :
    d.tensor D (u.comp (f.comp (op M g⁻¹))) v = u (d.tensor D f (op M g⁻¹ v)) := by
  let w := op M g⁻¹ v
  let F := LinearMap.mk₂ ℝ (fun X Y : real C ↦ D X (u (f (Y.val w))))
    (fun X Y Z ↦ by rw [map_add,LinearMap.add_apply])
    (fun t X Y ↦ by rw [map_smul,LinearMap.smul_apply])
    (fun X Y Z ↦ by simp only [Submodule.coe_add,LinearMap.add_apply,map_add])
    (fun t X Y ↦ by
      simp only [Submodule.coe_smul_of_tower,LinearMap.smul_apply,LinearMap.map_smul_of_tower])
  have h : ∀ X Y, F (adjointOp M g X) Y = u (D X (f (Y.val w))) :=
    fun X Y ↦ DFunLike.congr_fun (hu X) (f (Y.val w))
  have e (X Y) : F X (adjointOp M g⁻¹ Y) = D X (u (f (op M g⁻¹ (Y.val v)))) := by
    change D X (u (f ((adjointOp M g⁻¹ Y).val (op M g⁻¹ v)))) = _
    rw [adjointOp_apply]
  have hh := d.transfer M g F
  simp only [h,e] at hh
  simpa only [tensor_apply,LinearMap.comp_apply,map_sub,map_sum,w] using hh.symm

theorem tensor_mirror :
    d.tensor D + SectionTen.HarishChandra.mirror C.S (d.tensor D) =
      (2:ℂ) • SectionTen.HarishChandra.mixed (fun i ↦ (d.a i).val) (fun i ↦ D (d.a i)) := by
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro v
  have h (i) : C.S ((d.a i).val (C.S v)) = (d.a i).val v :=
    DFunLike.congr_fun (d.fixed i) v
  have e (j) : C.S ((d.p j).val (C.S v)) = -((d.p j).val v) :=
    DFunLike.congr_fun (d.flipped j) v
  simp only [LinearMap.add_apply,mirror_apply,tensor_apply,LinearMap.comp_apply,h,e,map_neg,sum_neg_distrib,
    two_smul,mixed_apply]
  abel

end CartanAxes
end BMSZ.Analysis.Polar.Lie
