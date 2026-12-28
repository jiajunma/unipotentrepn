import CombUnipotent.Theory.WavefrontKAdjoint

/-! # Absolute determinant of each change of compact frame -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {c : ℝ≥0}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

theorem radicalConj_det (k : compactFix C P) :
    |LinearMap.det (radicalConj k : realRadical C P →ₗ[ℝ] realRadical C P)| = 1 := by
  let f := radicalConj k
  let μ := radicalLebesgue C P
  let B := Metric.ball (0 : realRadical C P) 1
  have hB : IsOpen B := Metric.isOpen_ball
  have h₀ : μ B ≠ 0 := ne_of_gt (hB.measure_pos μ ⟨0,Metric.mem_ball_self zero_lt_one⟩)
  have h₁ : μ B ≠ ⊤ := measure_ball_lt_top.ne
  have h : μ (f '' B) = μ B := by
    have hw : μ.map f = μ := radicalConj_haar μ k
    calc
      μ (f '' B) = μ.map f (f '' B) := by rw [hw]
      _ = μ B := by
        rw [Measure.map_apply f.continuous.measurable (f.isOpenMap _ hB).measurableSet,
          Set.preimage_image_eq _ f.injective]
  rw [μ.addHaar_image_continuousLinearEquiv] at h
  have hd := (ENNReal.mul_left_inj h₀ h₁).mp (h.trans (one_mul _).symm)
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_one] using
    congrArg ENNReal.toReal hd

end BMSZ.Theory.WavefrontRow.Incidence.Germs
