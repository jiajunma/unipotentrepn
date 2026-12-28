import CombUnipotent.Theory.WavefrontSecantDifference

/-! # The secant transformation approaches twice the identity -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

attribute [local instance] groupTopology groupTopologicalGroup

theorem crossMatrix_continuous (C : ClassicalSpace V) :
    Continuous (fun p : C.realGroup × C.realGroup ↦ crossMatrix p.1 p.2) := by
  have hg := (group_embedding C).continuous
  exact (matrixBilinear.flip.continuous.comp (hg.comp continuous_snd)).clm_comp
    (matrixBilinear.continuous.comp (hg.comp (continuous_inv.comp continuous_fst)))

theorem secantOperator_continuous (C : ClassicalSpace V) :
    Continuous (fun p : C.realGroup × C.realGroup ↦ secantOperator p.1 p.2) := by
  unfold secantOperator
  apply Continuous.add (crossMatrix_continuous C)
  simpa only [Function.comp_def,Prod.swap] using
    (crossMatrix_continuous C).comp continuous_swap

theorem crossMatrix_one (x : Chart V) :
    crossMatrix (1 : C.realGroup) 1 x = x := by
  obtain ⟨X,rfl⟩ := chart.surjective x
  rw [crossMatrix_apply,inv_one,groupMatrix,matrixMul_apply,matrixMul_apply]
  change chart (1 * X * 1) = _
  rw [one_mul,mul_one]

theorem secantOperator_one (C : ClassicalSpace V) :
    secantOperator (1 : C.realGroup) 1 = (2 : ℝ) • ContinuousLinearMap.id ℝ (Chart V) := by
  ext1 v
  change crossMatrix (1 : C.realGroup) 1 v + crossMatrix (1 : C.realGroup) 1 v = (2 : ℝ) • v
  rw [crossMatrix_one,two_smul]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
