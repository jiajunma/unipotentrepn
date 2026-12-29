import CombUnipotent.Analysis.NativeSphericalWeight

/-! # Radial integrability at the two thresholds of the unitarity argument -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory

variable (A : ClassicalGroup)

theorem decay_add (η μ : ℝ) (g : A.G) :
    A.decay (η+μ) g = A.decay η g * A.decay μ g := by
  unfold decay
  rw [mul_add, add_mul, Real.exp_add]

theorem decay_lower : ∃ C : ℝ, 0 < C ∧ ∀ g,
    A.decay (A.sig.kind.nu A.sig.dim) g ≤ C * A.native.spherical g := by
  obtain ⟨D,hD,h⟩ := A.lemma_6_3
  have hm := Positive.Data.mult_pos A.sig.kind
  let ν := A.sig.kind.nu A.sig.dim
  refine ⟨psiConst A.sig.rank A.sig.kind.mult ν * D, mul_pos (Real.exp_pos _) hD, fun g ↦ ?_⟩
  rw [mul_assoc]
  exact (psi_comparison hm.le ν (A.native.coord g)).2.trans
    (mul_le_mul_of_nonneg_left (h g) (Real.exp_pos _).le)

variable (dg : Measure A.G) [dg.IsHaarMeasure]

theorem decay_two {η : ℝ} (hη : 0 < η) :
    Integrable (fun g ↦ A.decay η g * A.native.spherical g ^ 2) dg := by
  have hi := A.lemma_6_4 dg (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
    ⟨1, fun _ ↦ (map_one _).symm⟩ hη
  have hm := Positive.Data.mult_pos A.sig.kind
  have hc := (A.decay_cont η).mul (A.native.formula.cont.pow 2)
  refine (hi.const_mul (psiConst A.sig.rank A.sig.kind.mult η)).mono'
    hc.aestronglyMeasurable (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (A.decay_pos _ _).le (sq_nonneg _)), one_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (psi_comparison hm.le η (A.native.coord g)).2 (sq_nonneg _)

theorem decay_damped {η N : ℝ} (h : A.sig.kind.nu A.sig.dim < η + N) :
    Integrable (fun g ↦ A.decay N g * A.damped η g) dg := by
  let ν := A.sig.kind.nu A.sig.dim
  obtain ⟨C,hC,hb⟩ := A.decay_lower
  have hi := A.decay_two dg (sub_pos.mpr h)
  refine (hi.const_mul C).mono' ((A.decay_cont N).mul (A.damped_cont η)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (A.decay_pos _ _).le (A.damped_pos _ _).le)]
  let d := η + N - ν
  calc
    _ = A.decay ν g * (A.decay d g * A.native.spherical g) := by
      unfold damped
      rw [← mul_assoc, ← mul_assoc, ← decay_add, ← decay_add, show ν+d=N+η by unfold d; ring]
    _ ≤ C * A.native.spherical g * (A.decay d g * A.native.spherical g) :=
      mul_le_mul_of_nonneg_right (hb g) (A.damped_pos _ _).le
    _ = _ := by change _ = C * (A.decay d g * A.native.spherical g ^ 2); ring

theorem damped_square {η : ℝ} (h : 0 < η) :
    Integrable (fun g ↦ (A.damped η g)^2) dg := by
  have hi := A.decay_two dg (add_pos h h)
  simpa only [decay_add, damped, mul_pow, ← sq] using hi

theorem damped_spherical {η : ℝ} (h : 0 < η) :
    Integrable (fun g ↦ A.damped η g * A.native.spherical g) dg := by
  simpa only [damped, sq, mul_assoc] using A.decay_two dg h

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
