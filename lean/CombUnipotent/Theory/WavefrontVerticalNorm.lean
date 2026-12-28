import CombUnipotent.Theory.WavefrontGermFourier
import CombUnipotent.Classical.HoweTrace

/-! # Uniform change of norm under the compact Cartan group -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable (C) in
/-- Compare the matrix norm via the positive Hermitian form
attached to the chosen Cartan operator. -/
theorem matrix_bounds :
    (∃ a : ℝ, ∀ k : C.compactGroup, ‖chart k.val.toLinearMap‖ ≤ a) ∧
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (k : C.compactGroup) (T : Module.End ℂ V),
      ‖chart T‖ ≤ A * ‖chart (k.val.conj T)‖ := by
  let : NormedAddCommGroup V :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ V _ _ _ C.innerCore
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore C.innerCore.toCore
  let L : Module.End ℂ V ≃ₗ[ℂ] (V →L[ℂ] V) := LinearMap.toContinuousLinearMap
  let e := (L.symm.trans chart).toContinuousLinearEquiv
  have hk (k : C.compactGroup) : ‖L k.val.toLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    have h : ‖k.val x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ)]
      change (C.h (k.val x) (k.val x)).re = (C.h x x).re
      unfold ClassicalSpace.h
      rw [k.prop.2,k.prop.1.2,k.prop.1.1]
    exact le_of_sq_le_sq h.le (norm_nonneg _)
  constructor
  · refine ⟨‖e.toContinuousLinearMap‖,fun k ↦ ?_⟩
    change ‖e (L k.val.toLinearMap)‖ ≤ _
    exact (e.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_of_le_one_right e.toContinuousLinearMap.opNorm_nonneg (hk k))
  refine ⟨‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖,
    mul_nonneg e.toContinuousLinearMap.opNorm_nonneg e.symm.toContinuousLinearMap.opNorm_nonneg,fun k T ↦ ?_⟩
  let S := k.val.conj T
  have h : L T = (L (k⁻¹).val.toLinearMap).comp ((L S).comp (L k.val.toLinearMap)) := by
    ext x
    change T x = k.val.symm (k.val (T (k.val.symm (k.val x))))
    simp
  have hb : ‖L T‖ ≤ ‖L S‖ := by
    rw [h]
    exact (ContinuousLinearMap.opNorm_comp_le ..).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hk k⁻¹)).trans
      ((ContinuousLinearMap.opNorm_comp_le ..).trans
        (mul_le_of_le_one_right (norm_nonneg _) (hk k))))
  have hs := e.symm.toContinuousLinearMap.le_opNorm (chart S)
  change ‖L (chart.symm (chart S))‖ ≤ _ at hs
  rw [LinearEquiv.symm_apply_apply] at hs
  rw [mul_assoc]
  change ‖e (L T)‖ ≤ _
  exact (e.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (hb.trans hs) e.toContinuousLinearMap.opNorm_nonneg)

variable (C) in
theorem conjugation_lower :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (k : C.compactGroup) (T : Module.End ℂ V),
      ‖chart T‖ ≤ A * ‖chart (k.val.conj T)‖ :=
  (matrix_bounds C).2

end BMSZ.Theory.WavefrontRow.Incidence.Germs
