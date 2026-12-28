import CombUnipotent.Theory.WavefrontSheetCoordinates

/-! # A common test neighbourhood for all bounded nilpotent terms -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart}

theorem isolate (ht : RealElement C T) (hc : HasColumns T zs) :
    ∀ᶠ x in 𝓝 (chart T), RealElement C (chart.symm x) → Below (chart.symm x) zs →
      x ∈ stratum (RealClasses.ofMatrix ht hc) := by
  let := Euclidean.topology (Module.End ℂ V)
  have h : Tendsto chart.symm (𝓝 (chart T)) (𝓝 T) := by
    simpa only [LinearEquiv.symm_apply_apply] using
      (continuous_chart_symm (V := V)).tendsto (chart T)
  filter_upwards [h.eventually (Euclidean.ranks_near hc.nilpotent),
    h.eventually (Euclidean.conjugate_near ht hc.nilpotent)] with x hx hy hr hb
  have he (i) := (hx i).antisymm ((hb i).trans_eq (hc i).symm)
  obtain ⟨g,hg⟩ := hy hr he
  refine ⟨hr,fun i ↦ (he i).symm.trans (hc i),?_⟩
  exact (RealClasses.ofMatrix_eq _ _ _ _).mpr
    ⟨g.symm,⟨hg.symm.form,hg.symm.real⟩,hg.symm.act⟩

theorem stratum_unique {z w : RealClasses C zs} {x : Chart V}
    (hz : x ∈ stratum z) (hw : x ∈ stratum w) : z = w := by
  obtain ⟨_,_,rfl⟩ := hz
  obtain ⟨_,_,rfl⟩ := hw
  rfl

end BMSZ.Theory.WavefrontRow.Incidence
