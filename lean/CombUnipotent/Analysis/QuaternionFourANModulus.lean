import CombUnipotent.Analysis.QuaternionFourANChart

/-! # The modular character is the product of the four positive root factors -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QFour.AN
open Real Witt BMSZ.Analysis.Positive MeasureTheory MeasureTheory.Measure
open scoped ENNReal

theorem shear_modular (q : Quat) : modularCharacter (N q) = 1 := by
  apply RootChart.conjugate_square (b := A (log 2,0))
  apply Subtype.ext
  change torus (log 2,0) * shear q = shear q * shear q * torus (log 2,0)
  rw [torus_shear,← shear_add,shearScale,sub_zero,exp_log (by norm_num : (0:ℝ) < 2),two_smul]

theorem shift_modular (z : Herm) : modularCharacter (Z z) = 1 := by
  let t := (log 2/2,log 2/2)
  have he : shiftScale t z = z + z := by
    rw [shiftScale]
    simp only [t,add_halves,exp_log (by norm_num : (0:ℝ) < 2),two_smul,two_mul]
    rfl
  apply RootChart.conjugate_square (b := A t)
  apply Subtype.ext
  change torus t * shift z = shift z * shift z * torus t
  rw [torus_shift,he,shift_add]

theorem dilation_cont (t : Axis) : Continuous (dilation t) := by
  unfold dilation shearScale shiftScale
  exact continuous_id.prodMap ((continuous_const_smul _).prodMap
    ((continuous_const_mul _).prodMap ((continuous_const_mul _).prodMap
      (continuous_const_smul _))))

local instance prodHaar {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]
    [AddCommGroup X] [AddCommGroup Y] [TopologicalSpace X] [TopologicalSpace Y]
    [IsTopologicalAddGroup X] [IsTopologicalAddGroup Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y] [SecondCountableTopology X]
    [SecondCountableTopology Y] [BorelSpace X] [BorelSpace Y]
    [IsAddHaarMeasure (volume : Measure X)] [IsAddHaarMeasure (volume : Measure Y)] :
    IsAddHaarMeasure (volume : Measure (X × Y)) :=
  inferInstanceAs ((volume : Measure X).prod (volume : Measure Y)).IsAddHaarMeasure

theorem dim_quat : Module.finrank ℝ Quat = 4 := by
  rw [Module.finrank_prod,Complex.finrank_real_complex]

local instance hermHaar : IsAddHaarMeasure (volume : Measure Herm) := by
  let : IsAddHaarMeasure (volume : Measure (ℝ × Quat)) := prodHaar (X := ℝ) (Y := Quat)
  exact prodHaar (X := ℝ) (Y := ℝ × Quat)

theorem dilation_volume (t : Axis) :
    Measure.map (dilation t) volume = ENNReal.ofReal (exp (10*t.1+2*t.2)) • volume := by
  have hi := RootChart.id_map Axis
  have hq := RootChart.exp_map Quat (t.1-t.2)
  have hz := RootChart.exp_map Quat (t.1+t.2)
  have hx := RootChart.exp_map ℝ (2*t.1)
  have hy := RootChart.exp_map ℝ (2*t.2)
  have h₂ := RootChart.prod_map (measurable_const_smul _) (measurable_const_smul _) hy hz
  have h₃ := RootChart.prod_map (measurable_const_smul _)
    ((measurable_const_smul _).prodMap (measurable_const_smul _)) hx h₂
  have h₄ := RootChart.prod_map (measurable_const_smul _)
    ((measurable_const_smul _).prodMap
      ((measurable_const_smul _).prodMap (measurable_const_smul _))) hq h₃
  have hm := RootChart.prod_map measurable_id
    ((measurable_const_smul _).prodMap ((measurable_const_smul _).prodMap
      ((measurable_const_smul _).prodMap (measurable_const_smul _)))) hi h₄
  rw [dim_quat,Module.finrank_self] at hm
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at hm
  rw [show (0:ℝ)+(4*(t.1-t.2)+(1*(2*t.1)+(1*(2*t.2)+4*(t.1+t.2)))) =
    10*t.1+2*t.2 by ring] at hm
  rw [show -(t.1-t.2) = -t.1 - -t.2 by ring,show -(t.1+t.2)= -t.1 + -t.2 by ring,
    ← mul_neg,← mul_neg] at hm
  exact hm

theorem torus_modular (t : Axis) :
    (modularCharacter (A t) : ℝ) = exp (10*t.1+2*t.2) := by
  have h := chart.modular (A t) _ (dilation_cont t).measurable _ (conjugate t) (dilation_volume t)
  simpa only [ENNReal.coe_toReal,ENNReal.toReal_ofReal (exp_pos _).le] using congrArg ENNReal.toReal h

theorem modular (b : B) :
    (modularCharacter b : ℝ) = exp (10*(axisRead b.val).1+2*(axisRead b.val).2) := by
  have h : b = Z (shiftRead b.val) * (N (shearRead b.val) * A (axisRead b.val)) :=
    Subtype.ext (reconstruct b)
  conv_lhs => rw [h,map_mul,map_mul,shear_modular,shift_modular,one_mul,one_mul,torus_modular]

end BMSZ.Analysis.Principal.Model.QFour.AN
