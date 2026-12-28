import CombUnipotent.Theory.WavefrontChartVolume

/-! # Source support in the selected compact and middle patches -/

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

theorem integral_nonzero_point {E : Type} [MeasurableSpace E] {η : Measure E}
    {f : E → ℝ≥0∞} (h : (∫⁻ x, f x ∂η) ≠ 0) : ∃ x, f x ≠ 0 := by
  by_contra! hn
  exact h (by simp only [hn,lintegral_zero])

include ht in
theorem PatchWindow.source_mem {z : realRadical C P} (hz : z ∈ W.compact.domain)
    {y : Chart (middle C P)} (hy : y ∈ stratum (RealClasses.ofMatrix hN hn))
    {r : realRadical C P} (hr : q (planePoint hp (W.compact.rep z) y r) ≠ 0) :
    y ∈ W.source.coord '' W.source.domain := by
  have h := planePoint_fibre hp (W.compact.rep z) (real_orbit (hp := hp) hy) r
  have h' := W.recovered (ht hr) hz h
  rwa [readAt_planePoint] at h'

include hm ht

theorem PatchWindow.inner_restrict {z : realRadical C P} (hz : z ∈ W.compact.domain) :
    planeAverage hp μ ν q (W.compact.rep z) =
      ∫⁻ y in W.source.coord '' W.source.domain,
        ∫⁻ r, q (planePoint hp (W.compact.rep z) y r) ∂ν ∂μ := by
  refine lintegral_concentrated_support
    (W.source.open_domain.measurableSet.image_of_measurable_injOn
      W.source.measurable W.source.injective) ?_
  apply hm.mono
  intro y hy he
  obtain ⟨r,hr⟩ := integral_nonzero_point he
  exact W.source_mem ht hz hy hr

theorem PatchWindow.average_zero [SFinite ν] (hq : Measurable q)
    {k : C.compactGroup} (hk : flagOf P k ∈ A) (hk' : flagOf P k ∉ W.compact.region) :
    planeAverage hp μ ν q k = 0 := by
  apply (lintegral_eq_zero_iff (planePoint_inner hp ν hq k)).mpr
  apply hm.mono
  intro y hy
  by_contra he
  obtain ⟨r,hr⟩ := integral_nonzero_point he
  exact hk' (W.small (ht hr) (planePoint_fibre hp k (real_orbit (hp := hp) hy) r) hk)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
