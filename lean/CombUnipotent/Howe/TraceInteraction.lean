import CombUnipotent.Howe.TraceBrackets

/-!
# Commutation with the diagonal Lie action on Hom

The compact and noncompact contractions appear with opposite signs.
The dual axes include this sign, so the infinitesimal cancellation
is a single sum over the full real Lie algebra.
-/

noncomputable section
namespace BMSZ.AC

open Module LinearMap Analysis.Polar.Lie Analysis.RootDensity
open ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.HarishChandra
open scoped ComplexConjugate

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X]
  {Q : ClassicalSpace V} {s : Cover G Q} {R : Signature}

namespace HC
variable (M : HC s X) (A : CartanAxes Q R)

def realD : real Q →ₗ[ℝ] Module.End ℂ X :=
  (M.D.restrictScalars ℝ).comp (realInclusion Q)

theorem realD_bracket (Y Z : real Q) :
    M.realD (realBracket Y Z) = M.realD Y * M.realD Z - M.realD Z * M.realD Y :=
  M.lie (realInclusion Q Y) (realInclusion Q Z)

theorem tensor_axes (f : V →ₗ[ℂ] X) (v : V) :
    A.tensor M.realD f v = ∑ i, M.realD (A.axis i) (f ((A.dualAxis i).val v)) := by
  simp only [A.tensor_apply,Fintype.sum_sum_type,CartanAxes.axis,CartanAxes.dualAxis,
    Sum.elim_inl,Sum.elim_inr,Submodule.coe_neg,LinearMap.neg_apply,map_neg,
    Finset.sum_neg_distrib,sub_eq_add_neg]

theorem tensor_commutator (Z : real Q) :
    Commute (A.tensor M.realD) (diagonal Z.val (M.realD Z)) := by
  change _ * _ = _ * _
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro v
  let F := LinearMap.mk₂ ℝ (fun Y B : real Q ↦ M.realD Y (f (B.val v)))
    (fun Y B D ↦ by simp only [map_add,LinearMap.add_apply])
    (fun a Y B ↦ by simp only [map_smul,LinearMap.smul_apply])
    (fun Y B D ↦ by simp only [Submodule.coe_add,LinearMap.add_apply,map_add])
    (fun a Y B ↦ by
      simp only [Submodule.coe_smul_of_tower,LinearMap.smul_apply,LinearMap.map_smul_of_tower])
  have step (Y B : real Q) :
      M.realD Y (diagonal Z.val (M.realD Z) f (B.val v)) -
        (M.realD Z (M.realD Y (f (B.val v))) - M.realD Y (f (B.val (Z.val v)))) =
      -(F (realBracket Z Y) B) - F Y (realBracket Z B) := by
    change _ = -(M.realD (realBracket Z Y) (f (B.val v))) -
      M.realD Y (f ((Z.val * B.val - B.val * Z.val) v))
    simp only [realD_bracket,diagonal_apply,LinearMap.sub_apply,mul_apply_eq_comp,map_sub]
    abel
  apply sub_eq_zero.mp
  rw [mul_apply_eq_comp,mul_apply_eq_comp,diagonal_apply,tensor_axes,tensor_axes,
    tensor_axes,map_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  simp only [step,Finset.sum_sub_distrib,Finset.sum_neg_distrib,real_brackets,neg_neg,sub_self]

end HC
end BMSZ.AC
