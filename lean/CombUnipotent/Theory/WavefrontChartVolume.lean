import CombUnipotent.Theory.WavefrontChartTonelli

/-! # The common value in the order compact, middle, radical -/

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

theorem PatchWindow.volume_eq
    {q : Chart V → ℝ≥0∞} (hq : Measurable q) (a : ℝ≥0) :
    W.volumeIntegral a q =
      ∫⁻ z in W.compact.domain,
        (∫⁻ y in W.source.domain,
          (∫⁻ r, q (planePoint hp (W.compact.rep z) (W.source.coord y) r)
            ∂a • radicalLebesgue C P) * ENNReal.ofReal (W.source.weight y)
          ∂(modelBasis W.source.dim).addHaar) * ENNReal.ofReal (W.compact.density z)
        ∂radicalLebesgue C P := by
  rw [PatchWindow.volumeIntegral,W.basis_measure]
  exact rectangle_factors (F := q ∘ W.point) (hq.comp W.measurable)
    W.source.measurable_weight W.compact.density_measurable
    W.compact.density_nonneg a W.source.domain W.compact.domain

end BMSZ.Theory.WavefrontRow.Incidence.Germs
