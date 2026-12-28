import CombUnipotent.Theory.WavefrontAtlasInvariant

/-! # A two-point identity for the real orbit secant -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

attribute [local instance] groupTopology groupTopologicalGroup

def crossMatrix (g h : C.realGroup) : Chart V →L[ℝ] Chart V :=
  (matrixBilinear.flip (groupMatrix h)).comp (matrixBilinear (groupMatrix g⁻¹))

theorem crossMatrix_apply (g h : C.realGroup) (d : Chart V) :
    crossMatrix g h d = matrixMul (matrixMul (groupMatrix g⁻¹) d) (groupMatrix h) := rfl

def secantOperator (g h : C.realGroup) : Chart V →L[ℝ] Chart V :=
  crossMatrix g h + crossMatrix h g

theorem crossMatrix_left (g h : C.realGroup) (X : Module.End ℂ V) :
    crossMatrix g h (groupConj g (chart X)) = chart (X * (g⁻¹*h).val.toLinearMap) := by
  rw [crossMatrix_apply,groupConj,LinearEquiv.symm_apply_apply,groupMatrix,groupMatrix,
    matrixMul_apply,matrixMul_apply]
  apply congrArg chart
  ext x
  change g.val.symm (g.val (X (g.val.symm (h.val x)))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem crossMatrix_right (g h : C.realGroup) (X : Module.End ℂ V) :
    crossMatrix g h (groupConj h (chart X)) = chart ((g⁻¹*h).val.toLinearMap * X) := by
  rw [crossMatrix_apply,groupConj,LinearEquiv.symm_apply_apply,groupMatrix,groupMatrix,
    matrixMul_apply,matrixMul_apply]
  apply congrArg chart
  ext x
  change g.val.symm (h.val (X (h.val.symm (h.val x)))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem secant_mem (g h : C.realGroup) (X : Module.End ℂ V) :
    secantOperator g h (groupConj g (chart X) - groupConj h (chart X)) ∈ orbitTangent C X := by
  let a := (h⁻¹*g).val.toLinearMap - ((h⁻¹*g)⁻¹).val.toLinearMap
  refine ⟨chart a,?_,?_⟩
  · change RealElement C (chart.symm (chart a))
    rw [LinearEquiv.symm_apply_apply]
    exact group_skew (h⁻¹*g)
  let d := groupConj g (chart X) - groupConj h (chart X)
  change _ = crossMatrix g h d + crossMatrix h g d
  unfold d
  rw [map_sub (crossMatrix g h),map_sub (crossMatrix h g),crossMatrix_left,
    crossMatrix_right,crossMatrix_left,crossMatrix_right,orbitDifferential_eval]
  simp only [a,mul_inv_rev,inv_inv,mul_sub,sub_mul,map_sub]
  abel

end BMSZ.Theory.WavefrontRow.Incidence.Germs
