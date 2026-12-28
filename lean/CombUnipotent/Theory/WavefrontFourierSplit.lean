import CombUnipotent.Theory.WavefrontFourierUpper

/-! # Algebraic splitting into the Levi, strict upper and strict lower blocks -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical SchwartzMap ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable (hp : Isotropic C P)

theorem diagonal_axes (T : Module.End ℂ V) :
    keepBlocks hp T = firstAxis hp * T * firstAxis hp +
      (middleAxis hp * T * middleAxis hp + lastAxis hp * T * lastAxis hp) := by
  ext x
  rfl

theorem split_end (T : Module.End ℂ V) :
    keepBlocks hp T + upperPart hp T + C.theta (upperPart hp (C.theta T)) = T := by
  have e : firstAxis hp + (middleAxis hp + lastAxis hp) = 1 := by
    ext x
    exact axes_sum hp x
  conv_rhs =>
    rw [← one_mul T,← mul_one (1 * T),← e]
  rw [diagonal_axes]
  simp only [upperPart,map_add,C.theta_mul,theta_first,theta_middle,theta_last,C.theta_sq,
    mul_add,add_mul]
  abel

theorem keep_eq_sub (T : Module.End ℂ V) :
    keepBlocks hp T = T - upperPart hp T - C.theta (upperPart hp (C.theta T)) := by
  rw [eq_sub_iff_add_eq,eq_sub_iff_add_eq,add_right_comm,split_end]

theorem keep_real (h : C.IsReal T) : C.IsReal (keepBlocks hp T) := by
  rw [keep_eq_sub]
  intro x
  simp only [LinearMap.sub_apply,map_sub]
  rw [h,upper_real hp h,C.theta_real (upper_real hp (C.theta_real h))]

theorem keep_skew (h : T ∈ C.g) : keepBlocks hp T ∈ C.g := by
  rw [keep_eq_sub]
  exact C.g.sub_mem (C.g.sub_mem h (upper_skew hp h))
    (C.theta_mem_g (upper_skew hp (C.theta_mem_g h)))

end BMSZ.Theory.WavefrontRow.Incidence.Germs
