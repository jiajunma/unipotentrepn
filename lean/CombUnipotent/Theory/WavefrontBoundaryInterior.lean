import CombUnipotent.Theory.WavefrontBoundaryFinite

/-! # Local finiteness along the orbit from the regular exponential charts -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

theorem KKSChart.finite_at {z : RealClasses C zs} (p : KKSChart z)
    {x : Chart V} (ht : x ∈ p.target) :
    FiniteAt (kirillovMeasure z) x := by
  let y := p.read x
  let B := Metric.closedBall y 1
  let c := p.weight y + 1
  have he : B ∩ {u | p.weight u < c} ∈ 𝓝 y :=
    inter_mem (Metric.closedBall_mem_nhds _ one_pos)
      ((isOpen_lt p.continuous_weight continuous_const).mem_nhds (lt_add_one (p.weight y)))
  obtain ⟨U,hu,ho,hm⟩ := mem_nhds_iff.mp (inter_mem (p.open_target.mem_nhds ht)
    ((p.smooth_read x ht).continuousAt.preimage_mem_nhds he))
  have hp : U ⊆ p.target := fun _ h ↦ (hu h).1
  have hb {u} (h : u ∈ p.domain ∩ p.coord ⁻¹' U) : u ∈ B ∩ {v | p.weight v < c} := by
    have e : p.read (p.coord u) ∈ B ∩ {v | p.weight v < c} := (hu h.2).2
    rwa [p.left h.1] at e
  refine ⟨U,ho.mem_nhds hm,?_⟩
  have he' : kirillovMeasure z U = p.measure U := by
    rw [← (kksAtlas z).patch_restrict p,Measure.restrict_apply ho.measurableSet,
      Set.inter_eq_self_of_subset_left hp]
    rfl
  rw [he',← setLIntegral_one U,KKSChart.measure,
    param_restrict _ p.measurable p.measurable_weight _ ho.measurableSet measurable_const]
  simp only [one_mul]
  refine lt_of_le_of_lt (setLIntegral_mono (g := fun _ ↦ ENNReal.ofReal c)
    measurable_const fun _ h ↦ ENNReal.ofReal_le_ofReal (le_of_lt (hb h).2)) ?_
  refine lt_of_le_of_lt (lintegral_mono_set (t := B) (fun _ h ↦ (hb h).1)) ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall _ _).measure_lt_top

theorem kirillov_finite_at {z : RealClasses C zs} (x : Chart V) (hx : x ∈ stratum z) :
    FiniteAt (kirillovMeasure z) x := by
  obtain ⟨p,hp⟩ := kks_atlas z x hx
  exact p.finite_at hp

end BMSZ.Theory.WavefrontRow.Incidence.Germs
