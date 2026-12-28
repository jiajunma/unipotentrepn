import CombUnipotent.Theory.WavefrontChartSupport

/-! # The middle integration rule for a fixed compact parameter -/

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

variable {hp : Isotropic C P} {A : Set (Submodule ℂ V)} {c : ℝ≥0}
  {u : RealClasses hp.adapted.space ys} {v : RealClasses C zs}
  {hN : RealElement hp.adapted.space N} {hn : HasColumns N ys}
  (W : PatchWindow hp N (RealClasses.ofMatrix hN hn) v A c)
  {μ : Measure (Chart (middle C P))} {ν : Measure (realRadical C P)} {q : Chart V → ℝ≥0∞}
  (hm : ∀ᵐ y ∂μ, y ∈ stratum (RealClasses.ofMatrix hN hn))
  (ht : Function.support q ⊆ W.target)

include hm ht

theorem PatchWindow.average_source [SFinite ν] (hq : Measurable q)
    (hu : LiouvilleRule (RealClasses.ofMatrix hN hn) μ)
    {z : realRadical C P} (hz : z ∈ W.compact.domain) :
    planeAverage hp μ ν q (W.compact.rep z) =
      ∫⁻ y in W.source.domain,
        (∫⁻ r, q (planePoint hp (W.compact.rep z) (W.source.coord y) r) ∂ν) *
          ENNReal.ofReal (W.source.weight y) ∂(modelBasis W.source.dim).addHaar := by
  rw [W.inner_restrict hm ht hz]
  exact hu (modelBasis W.source.dim) W.source.open_domain W.source.coord W.source.measurable
    W.source.injective W.source.image W.source.weight W.source.measurable_weight W.source.density
    _ (planePoint_inner hp ν hq (W.compact.rep z))

theorem PatchWindow.restrict_region [SFinite ν] (hq : Measurable q) (ha : IsOpen A) :
    (∫⁻ k in {k : C.compactGroup | flagOf P k ∈ A},
      planeAverage hp μ ν q k ∂compactHaar C) =
      ∫⁻ k in {k : C.compactGroup | flagOf P k ∈ W.compact.region},
        planeAverage hp μ ν q k ∂compactHaar C := by
  have hf : Continuous (flagOf (C := C) P) := compact_flag_continuous C P
  change (∫⁻ k in flagOf P ⁻¹' A, planeAverage hp μ ν q k ∂compactHaar C) =
    ∫⁻ k in flagOf P ⁻¹' W.compact.region, planeAverage hp μ ν q k ∂compactHaar C
  rw [← lintegral_indicator (ha.preimage hf).measurableSet,
    ← lintegral_indicator (W.compact.open_region.preimage hf).measurableSet]
  apply lintegral_congr
  intro k
  by_cases hk : flagOf P k ∈ W.compact.region
  · rw [Set.indicator_of_mem (show k ∈ flagOf P ⁻¹' A from W.region_le hk),
      Set.indicator_of_mem (show k ∈ flagOf P ⁻¹' W.compact.region from hk)]
  rw [Set.indicator_of_notMem (show k ∉ flagOf P ⁻¹' W.compact.region from hk)]
  by_cases he : flagOf P k ∈ A
  · rw [Set.indicator_of_mem (show k ∈ flagOf P ⁻¹' A from he)]
    exact W.average_zero hm ht hq he hk
  exact Set.indicator_of_notMem (show k ∉ flagOf P ⁻¹' A from he) _

end BMSZ.Theory.WavefrontRow.Incidence.Germs
