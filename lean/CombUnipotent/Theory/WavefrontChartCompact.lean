import CombUnipotent.Theory.WavefrontChartSource

/-! # Passing to the actual compact quotient coordinates -/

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
  {u : RealClasses hp.adapted.space ys} {v : RealClasses C (induceComplex s (finrank ℂ P) ys)}
  {hN : RealElement hp.adapted.space N} {hn : HasColumns N ys}
  (W : PatchWindow hp N (RealClasses.ofMatrix hN hn) v A c)
  {μ : Measure (Chart (middle C P))} {ν : Measure (realRadical C P)} {q : Chart V → ℝ≥0∞}
  (hm : ∀ᵐ y ∂μ, y ∈ stratum (RealClasses.ofMatrix hN hn))
  (ht : Function.support q ⊆ W.target)

include hm ht

theorem PatchWindow.compact_rule [SFinite μ] [ν.IsAddHaarMeasure] (hq : Measurable q)
    (hi : AdInvariant hp.adapted.space μ) (ha : IsOpen A) :
    (∫⁻ p in {p : Domain C P | mark p ∈ A}, q (base hp p)
      ∂μ.prod (verticalMeasure (compactHaar C) ν)) =
      ∫⁻ z in W.compact.domain, planeAverage hp μ ν q (W.compact.rep z) *
        ENNReal.ofReal (W.compact.density z) ∂radicalLebesgue C P := by
  have hr : ∀ᵐ y ∂μ, y ∈ realLie hp.adapted.space :=
    hm.mono fun _ hy ↦ hy.choose
  refine (planeAverage_integral hp μ ν (compactHaar C) hq ha).trans ?_
  refine (W.restrict_region hm ht hq ha).trans ?_
  exact W.compact.quotient _ (planeAverage_measurable hp μ ν hq)
    (planeAverage_flag hp μ ν hq hr hi)

theorem PatchWindow.source_volume [SFinite μ] [NeZero c]
    (U : realRadical C P ≃L[ℝ] realRadical C P) (hq : Measurable q)
    (hi : AdInvariant hp.adapted.space μ)
    (hu : LiouvilleRule (RealClasses.ofMatrix hN hn) μ) (ha : IsOpen A) :
    (∫⁻ p in {p : Domain C P | mark p ∈ A}, q (base hp p)
      ∂μ.prod (verticalMeasure (compactHaar C) (radicalHaar U c))) =
      W.volumeIntegral (radicalScale U c) q := by
  rw [W.compact_rule hm ht hq hi ha,W.volume_eq hq]
  apply setLIntegral_congr_fun W.compact.open_domain.measurableSet
  intro z hz
  dsimp only
  rw [W.average_source hm ht hq hu hz,← radicalHaar_eq U c]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
