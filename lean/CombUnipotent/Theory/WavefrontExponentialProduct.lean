import CombUnipotent.Theory.WavefrontSecantParameter

/-! # Derivatives of products of real isometries -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {g : E → C.realGroup}

theorem matrixMul_contDiff {f h : E → Chart V} (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h) :
    ContDiff ℝ 1 (fun p ↦ matrixMul (f p) (h p)) :=
  (matrixBilinear.contDiff.comp hf).clm_apply hh

theorem groupInverse_contDiff (hg : ContDiff ℝ 1 (fun t ↦ groupMatrix (g t))) :
    ContDiff ℝ 1 (fun t ↦ groupMatrix (g t)⁻¹) := by
  simp only [groupMatrix_inv]
  exact (LinearMap.toContinuousLinearMap ((adjointMatrix C).restrictScalars ℝ)).contDiff.comp hg

theorem groupConj_contDiff (hg : ContDiff ℝ 1 (fun t ↦ groupMatrix (g t))) (y : Chart V) :
    ContDiff ℝ 1 (fun t ↦ groupConj (g t) y) := by
  simp only [groupConj_matrix]
  exact matrixMul_contDiff (matrixMul_contDiff hg contDiff_const) (groupInverse_contDiff hg)

theorem groupMatrix_one_mul (C : ClassicalSpace V) (d : Chart V) :
    matrixMul (groupMatrix (1 : C.realGroup)) d = d := by
  obtain ⟨D,rfl⟩ := chart.surjective d
  rw [groupMatrix,matrixMul_apply]
  change chart (1 * D) = _
  rw [one_mul]

theorem groupMatrix_mul_one (C : ClassicalSpace V) (d : Chart V) :
    matrixMul d (groupMatrix (1 : C.realGroup)) = d := by
  obtain ⟨D,rfl⟩ := chart.surjective d
  rw [groupMatrix,matrixMul_apply]
  change chart (D * 1) = _
  rw [mul_one]

theorem matrixMul_zero_right (d : Chart V) : matrixMul d 0 = 0 := by
  simp [matrixMul]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
