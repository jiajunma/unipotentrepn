import CombUnipotent.Theory.WavefrontLocalKOperator

/-! # A local defining equation for the compact stabilizer -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

variable (hp : Isotropic C P)

def skewProjection (g : C.compactGroup) : realRadical C P :=
  flagProjection hp (compactMatrix g - compactMatrix g⁻¹)

theorem skewProjection_zero (g : C.compactGroup) :
    skewProjection hp g = 0 ↔
      ∀ x ∈ P, (g.val.toLinearMap - (g⁻¹).val.toLinearMap) x ∈ P := by
  rw [skewProjection,compactMatrix,compactMatrix,← map_sub]
  have hr : chart (g.val.toLinearMap - (g⁻¹).val.toLinearMap) ∈ realLie C := by
    change RealElement C (chart.symm (chart _))
    rw [LinearEquiv.symm_apply_apply]
    exact group_skew (asRealK g)
  rw [flagProjection_zero hp hr]
  exact ⟨fun h ↦ by simpa only [LinearEquiv.symm_apply_apply] using h.2,
    fun h ↦ ⟨hr,by simpa only [LinearEquiv.symm_apply_apply] using h⟩⟩

theorem skewProjection_fixed {g : C.compactGroup} (he : flagOf P g = P) :
    skewProjection hp g = 0 := by
  rw [skewProjection,compactMatrix,compactMatrix,← map_sub]
  have h := parabolic_skew (asRealK g) he
  exact (flagProjection_zero hp h.1).mpr h

theorem skewProjection_near :
    ∀ᶠ g : C.compactGroup in 𝓝 1, skewProjection hp g = 0 ↔ flagOf P g = P := by
  obtain ⟨U,hU,hp'⟩ := plane_idempotent P
  filter_upwards [blockOperator_small C U] with g hg
  refine ⟨fun h ↦ ?_,skewProjection_fixed hp⟩
  have he := (plane_block hU hp' _).mpr ((skewProjection_zero hp g).mp h)
  rw [mul_sub,sub_mul,sub_eq_zero] at he
  have hab : g.val.toLinearMap * (g⁻¹).val.toLinearMap = 1 :=
    LinearMap.ext fun _ ↦ g.val.apply_symm_apply _
  have hd : (1-U)*g.val.toLinearMap*U = 0 := by
    apply hg
    rw [blockOperator_apply]
    exact congrArg chart (skew_block_error hU hab he)
  have ha := (plane_block hU hp' _).mp hd
  have hb := (plane_block hU hp' _).mp (he.symm.trans hd)
  ext x
  rw [flagOf,Submodule.mem_map_equiv]
  refine ⟨?_,hb x⟩
  intro hx
  simpa only [LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply] using ha _ hx

end BMSZ.Theory.WavefrontRow.Incidence.Germs
