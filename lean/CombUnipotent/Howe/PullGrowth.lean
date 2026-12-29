import CombUnipotent.Howe.PullDerivative
import CombUnipotent.Howe.MatrixGrowth
import CombUnipotent.Analysis.NativeCategory
import CombUnipotent.Analysis.SchwartzComplete

/-!
# Polynomial bounds for every linear pullback

The same matrix bound controls derivatives by the inverse action
and spatial weights by the forward action.
-/

noncomputable section
namespace BMSZ.Howe.LinearPull
open Analysis Analysis.SectionTen Analysis.Principal.Model.QMat
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Analysis.Symplectic.RadialGrowth
open scoped SchwartzMap NNReal

variable {G E : Type} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : G →* (E →L[ℝ] E))

theorem single_bound (g : G) {B : ℝ} (h : ‖ρ g‖ ≤ B) (hi : ‖ρ g⁻¹‖ ≤ B)
    (k n : ℕ) (u : 𝓢(E,ℂ)) :
    SchwartzMap.seminorm ℂ k n (pull ρ g u) ≤
      B ^ (k+n) * SchwartzMap.seminorm ℂ k n u := by
  have hb := (norm_nonneg _).trans h
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (mul_nonneg (pow_nonneg hb _) (apply_nonneg _ _))
  intro x
  refine (Pullback.rapid_bound (change ρ) u g k n x).trans ?_
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (pow_le_pow_left₀ (norm_nonneg _) h k) (pow_le_pow_left₀ (norm_nonneg _) hi n)
      (by positivity) (pow_nonneg hb _)) (apply_nonneg _ _)

variable {A : ClassicalGroup} [FiniteDimensional ℝ E] (T : A.G →* (E →L[ℝ] E))

omit [FiniteDimensional ℝ E] in
theorem growth (h : Continuous T) : Uniform (weight A.native.coord) (pull T) := by
  obtain ⟨c,d,hc,hd⟩ := norm_growth (A := A) T h
  let b : ℝ≥0 := ⟨c,zero_le_one.trans hc⟩
  intro p hp
  let r := schwartzSeminormFamily ℂ E ℂ
  obtain ⟨s,C,_,hs⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E ℂ) p hp
  have ht : Continuous ⇑(s.sup r) :=
    Seminorm.continuous_finsetSup fun i _ ↦ SchwartzMap.continuous_seminorm i.1 i.2
  let m := s.sup (fun i ↦ i.1 + i.2)
  refine ⟨d*m,C • b ^ m • s.sup r,continuous_const.mul (continuous_const.mul ht),fun g u ↦ ?_⟩
  let w := weight A.native.coord g
  let B := c * w ^ d
  have hw : 1 ≤ w := weight_one _ _
  have hb : 1 ≤ B := one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hw)
  have hi : ‖T g⁻¹‖ ≤ B := by
    have h' := hd g⁻¹
    rwa [weight,A.mass_inverse] at h'
  have hsup : s.sup r (pull T g u) ≤ B ^ m * s.sup r u := by
    apply Seminorm.finset_sup_apply_le (mul_nonneg (zero_le_one.trans (one_le_pow₀ hb))
      (apply_nonneg _ _))
    intro i hsi
    refine (single_bound T g (hd g) hi i.1 i.2 u).trans ?_
    exact mul_le_mul (pow_le_pow_right₀ hb (Finset.le_sup (f := fun j ↦ j.1 + j.2) hsi))
      ((Finset.le_sup (f := r) hsi) u) (apply_nonneg _ _) (zero_le_one.trans (one_le_pow₀ hb))
  refine (hs (pull T g u)).trans ((mul_le_mul_of_nonneg_left hsup C.2).trans_eq ?_)
  change (C:ℝ) * ((c * w ^ d) ^ m * s.sup r u) =
    w ^ (d*m) * ((C:ℝ) * (c ^ m * s.sup r u))
  rw [mul_pow,pow_mul]
  ring

theorem moderate (h : Continuous T) : SmoothModerate A (pull T) := by
  refine ⟨(schwartz_withSeminorms ℂ E ℂ).toPolynormableSpace,inferInstance,inferInstance,
    ?_,strong T h,fun p hp ↦ smooth T h hp,growth T h⟩
  rw [IsUniformAddGroup.rightUniformSpace_eq]
  exact inferInstance

end BMSZ.Howe.LinearPull
