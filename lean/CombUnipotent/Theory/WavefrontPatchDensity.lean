import CombUnipotent.Theory.WavefrontPatchBasis

/-! # The target orbital density on the window -/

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
  (U : realRadical C P ≃L[ℝ] realRadical C P)
  (hU : ∀ z y, 2 * Real.pi * inner ℝ z (U y) = radicalPhase C P z y)
  (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
  (hd : finrank ℂ (middle C P) = ys.sum) (hb : second ys ≤ finrank ℂ P) [NeZero c]

include hs hk hd hb hU

theorem PatchWindow.density (p : W.Parameters) (h : p ∈ W.area) :
    ParamDensity C W.basis W.point p (W.weight (radicalScale U c) p) := by
  exact sectionPoint_density (p := p) (W.regular hs hk hd hb h) U hU c
    (W.compact.differential p.2.2 h.1.2.2) (radicalBasis C P) (W.source.density p.2.1 h.1.2.1)

theorem PatchWindow.target_integral {μ : Measure (Chart V)} (hu : LiouvilleRule v μ)
    (q : Chart V → ℝ≥0∞) (hq : Measurable q) :
    (∫⁻ t in W.target ∩ stratum v, q t ∂μ) =
      ∫⁻ p in W.area, q (W.point p) * ENNReal.ofReal (W.weight (radicalScale U c) p)
        ∂W.basis.addHaar := by
  rw [← W.image_eq]
  exact hu W.basis W.open_area W.point W.measurable W.injective W.maps_to
    _ (W.weight_measurable _) (W.density U hU hs hk hd hb) q hq

end BMSZ.Theory.WavefrontRow.Incidence.Germs
