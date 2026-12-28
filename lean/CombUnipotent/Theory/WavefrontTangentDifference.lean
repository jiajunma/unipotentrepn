import CombUnipotent.Theory.WavefrontTangentSkew

/-! # A finite difference in the parabolic orbit differential -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

theorem skew_difference (g : C.realGroup) (X R : Module.End ℂ V) {t : ℝ}
    (h : groupConj g (chart X) = chart X + t • chart R) :
    orbitDifferential X (chart (g.val.toLinearMap - (g⁻¹).val.toLinearMap)) =
      t • chart (R * g.val.toLinearMap + (g⁻¹).val.toLinearMap * R) := by
  have he : g.val.conj X = X + (t : ℂ) • R := by
    apply chart.injective
    rw [groupConj,LinearEquiv.symm_apply_apply] at h
    rw [map_add,map_smul,h,Complex.coe_smul]
  have hl : g.val.toLinearMap * X = (X + (t : ℂ) • R) * g.val.toLinearMap := by
    ext v
    exact (conj_eq.mp he v).symm
  have hr : (g⁻¹).val.toLinearMap * (X + (t : ℂ) • R) = X * (g⁻¹).val.toLinearMap := by
    ext v
    rw [← he]
    change g.val.symm (g.val (X (g.val.symm v))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  rw [orbitDifferential_eval,← Complex.coe_smul,← chart.map_smul]
  apply congrArg chart
  rw [sub_mul,mul_sub,hl,← hr,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_add]
  abel

end BMSZ.Theory.WavefrontRow.Incidence.Germs
