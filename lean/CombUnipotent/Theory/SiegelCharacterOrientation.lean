import CombUnipotent.Theory.SiegelCharacterReal

/-! # The intrinsic orientation character and its evaluation -/

noncomputable section

namespace BMSZ.Theory.SiegelCharacter
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate

open ClassicalSpace Siegel Siegel.Datum ContinuousLinearMap

variable {U I P V : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {D : Datum I U} [Group P] [TopologicalSpace P] (S : D.Parabolic P)
  [AddCommGroup V] [Module ℂ V] (E : D.Paper V)

/-- The determinant is taken over the complex space in (6.5).
The determinant of its underlying real endomorphism would erase the sign. -/
def orientation : P →* ℂ where
  toFun p := S.complexDet E p / ‖S.complexDet E p‖
  map_one' := by rw [map_one,norm_one,Complex.ofReal_one,div_one]
  map_mul' x y := by rw [map_mul,norm_mul,Complex.ofReal_mul,mul_div_mul_comm]

theorem orientation_continuous : Continuous (orientation S E) :=
  (S.complexDet_cont E).div (S.complexDet_cont E).norm.ofReal
    (fun p ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (S.complexDet_ne E p)))

theorem orientation_det {p : P} {d : ℝ} (hd : S.complexDet E p = (d : ℂ)) :
    orientation S E p = if 0 < d then 1 else -1 := by
  have hn := S.complexDet_ne E p
  rw [hd,Complex.ofReal_ne_zero] at hn
  change S.complexDet E p / ‖S.complexDet E p‖ = _
  rw [hd,Complex.norm_real,Real.norm_eq_abs]
  split
  · rename_i h
    rw [abs_of_pos h,div_self (Complex.ofReal_ne_zero.mpr hn)]
  · rename_i h
    rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hn),Complex.ofReal_neg,div_neg,
      div_self (Complex.ofReal_ne_zero.mpr hn)]

theorem orientation_value (p : P) : orientation S E p = 1 ∨ orientation S E p = -1 := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_injective E.e.toLinearMap E.e.injective
  have : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  have he : S.complexDet E p = ((S.complexDet E p).re : ℂ) :=
    (Complex.conj_eq_iff_re.mp (det_fixed E.J (E.complexBlock (S.A p)) E.J_onto
      (E.commute_real (S.A p)))).symm
  rw [orientation_det S E he]
  split <;> simp

theorem orientation_sq (p : P) : orientation S E p ^ 2 = 1 :=
  sq_eq_one_iff.mpr (orientation_value S E p)

theorem orientation_kernel {p : P} (h : S.T p = 1) : orientation S E p = 1 := by
  have he : S.A p = S.A 1 := by
    apply Subtype.ext
    change S.top p = S.top 1
    unfold Siegel.Datum.Parabolic.top
    rw [h,map_one]
  have hd : S.complexDet E p = S.complexDet E 1 :=
    congrArg (fun a ↦ (E.complexBlock a).det) he
  change S.complexDet E p / ‖S.complexDet E p‖ = _
  rw [hd,map_one,norm_one,Complex.ofReal_one,div_one]

end BMSZ.Theory.SiegelCharacter
