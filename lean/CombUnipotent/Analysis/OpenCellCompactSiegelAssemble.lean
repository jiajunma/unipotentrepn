import CombUnipotent.Analysis.OpenCellCompactSiegelLaws

/-! # Assembling a group element from any admissible pair of blocks -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
namespace Siegel
open ContinuousLinearMap
variable {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
namespace Datum
variable (D : Datum I U)

def assemble (A B Y : (U →L[ℝ] U)) : (U × U) →L[ℝ] (U × U) :=
  ((A.comp (fst ℝ U U)) + Y.comp (B.comp (snd ℝ U U))).prod (B.comp (snd ℝ U U))

omit [FiniteDimensional ℝ U] in
theorem assemble_apply (A B Y : (U →L[ℝ] U)) (x : U × U) :
    assemble A B Y x = (A x.1 + Y (B x.2),B x.2) := rfl

theorem inv_mem (A C : (U →L[ℝ] U)) (ha : A ∈ D.levi) (hc : A*C = 1) (hd : C*A = 1) :
    C ∈ D.levi := by
  intro i
  calc
    _ = C*D.a i*(A*C) := by rw [hc,mul_one]
    _ = _ := by rw [← mul_assoc,mul_assoc C (D.a i),← ha i,← mul_assoc,hd,one_mul]

theorem assembled (A C : (U →L[ℝ] U)) (Y : D.rad) (ha : A ∈ D.levi)
    (hc : A*C = 1) (hd : C*A = 1) :
    D.preserving (assemble A (adjoint C) Y.val) := by
  let B := adjoint C
  have hb (x : U) : adjoint A (B x) = x :=
    DFunLike.congr_fun (show adjoint A * adjoint C = 1 by rw [← adj_mul,hd,adjoint_one]) x
  have he (x y) : ⟪A x,B y⟫_ℝ = ⟪x,y⟫_ℝ := by rw [← adjoint_inner_right,hb]
  have he' (x y) : ⟪B x,A y⟫_ℝ = ⟪x,y⟫_ℝ := by rw [← adjoint_inner_left,hb]
  refine ⟨?_,?_,fun _ ↦ map_zero B⟩
  · intro x y
    change ⟪A y.1 + Y.val (B y.2),B x.2⟫_ℝ + D.sign * ⟪B y.2,A x.1 + Y.val (B x.2)⟫_ℝ = _
    rw [inner_add_left,inner_add_right,he,he',mul_add,add_add_add_comm,Y.prop.2,add_zero]
    rfl
  · intro i x
    have h₁ (z) : A (D.a i z) = D.a i (A z) := DFunLike.congr_fun (ha i) z
    have h₂ (z) : B (D.dual i z) = D.dual i (B z) :=
      DFunLike.congr_fun (D.comm_dual C (D.inv_mem A C ha hc hd) i) z
    have h₃ (z) : Y.val (D.dual i z) = D.a i (Y.val z) :=
      DFunLike.congr_fun (Y.prop.1 i) z
    change (A (D.a i x.1) + Y.val (B (D.dual i x.2)),B (D.dual i x.2)) =
      (D.a i (A x.1+Y.val (B x.2)),D.dual i (B x.2))
    rw [h₁,h₂,h₃,map_add]

end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
