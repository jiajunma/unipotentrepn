import CombUnipotent.Theory.WavefrontTangentAlgebra

/-! # Taking the skew part of a flag stabilizer -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

omit [FiniteDimensional ℂ V] in
theorem group_skew (g : C.realGroup) :
    RealElement C (g.val.toLinearMap - (g⁻¹).val.toLinearMap) := by
  have h (g : C.realGroup) (x y : V) :
      C.B (g.val x) y = C.B x ((g⁻¹).val y) := by
    simpa only [LinearEquiv.apply_symm_apply] using! g.prop.1 x (g.val.symm y)
  constructor
  · intro x y
    simp only [LinearMap.sub_apply,LinearEquiv.coe_toLinearMap,map_sub,h,inv_inv]
    abel
  intro x
  simp only [LinearMap.sub_apply,LinearEquiv.coe_toLinearMap,map_sub,
    g.prop.2 x,(g⁻¹).prop.2 x]

theorem parabolic_skew (g : C.realGroup) (hg : P.map g.val.toLinearMap = P) :
    chart (g.val.toLinearMap - (g⁻¹).val.toLinearMap) ∈ parabolicLie C P := by
  have he : ∀ x, g.val.symm x ∈ P ↔ x ∈ P := by
    intro x
    rw [← P.mem_map_equiv,hg]
  constructor
  · change RealElement C (chart.symm (chart _))
    rw [LinearEquiv.symm_apply_apply]
    exact group_skew g
  intro x hx
  rw [LinearEquiv.symm_apply_apply,LinearMap.sub_apply]
  exact P.sub_mem ((he (g.val x)).mp (by simpa only [LinearEquiv.symm_apply_apply] using hx))
    ((he x).mpr hx)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
