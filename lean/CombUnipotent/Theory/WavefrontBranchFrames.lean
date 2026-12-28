import CombUnipotent.Theory.WavefrontBranchPlane
import CombUnipotent.Theory.WavefrontVerticalHaar

/-! # Matrix formulas in the fixed auxiliary Euclidean frame -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

def framedOperator : Chart V →ₗ[ℂ] (Frame V →L[ℂ] Frame V) :=
  LinearMap.toContinuousLinearMap.toLinearMap.comp
    (frame.conj.toLinearMap.comp chart.symm.toLinearMap)

def frameChart : (Frame V →L[ℂ] Frame V) →ₗ[ℂ] Chart (Frame V) :=
  chart.toLinearMap.comp LinearMap.toContinuousLinearMap.symm.toLinearMap

def framedEquiv (g : V ≃ₗ[ℂ] V) : Frame V ≃ₗ[ℂ] Frame V :=
  (frame.symm.trans g).trans frame

theorem framed_action (g : V ≃ₗ[ℂ] V) (v : Frame V) :
    framedOperator (chart g.toLinearMap) v = framedEquiv g v := by
  change frame (chart.symm (chart g.toLinearMap) (frame.symm v)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem framed_plane (Q : Submodule ℂ V) (g : V ≃ₗ[ℂ] V) :
    projection (Q.map g.toLinearMap) =
      frameChart ((Q.map frame.toLinearMap).map (framedEquiv g).toLinearMap).starProjection := by
  have e : (Q.map g.toLinearMap).map frame.toLinearMap =
      (Q.map frame.toLinearMap).map (framedEquiv g).toLinearMap := by
    ext x
    simp only [Submodule.mem_map_equiv,framedEquiv,LinearEquiv.trans_symm,
      LinearEquiv.trans_apply,LinearEquiv.symm_symm,LinearEquiv.symm_apply_apply]
  exact congrArg (fun R : Submodule ℂ (Frame V) ↦ frameChart R.starProjection) e

end BMSZ.Theory.WavefrontRow.Incidence.Germs
