import CombUnipotent.Theory.WavefrontStabilizerAverage

/-! # The orbital average depends only on the compact flag -/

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
  (μ : Measure (Chart (middle C P))) (ν : Measure (realRadical C P))
  {f : Chart V → ℝ≥0∞}

def AdInvariant (C : ClassicalSpace V) (μ : Measure (Chart V)) : Prop :=
  ∀ g : C.realGroup, μ.map (groupConj g) = μ

theorem groupConj_measurable (g : C.realGroup) : Measurable (groupConj g) := by
  let L := (chart.symm.trans (g.val.conj.trans chart))
  exact L.continuous_of_finiteDimensional.measurable

theorem planeAverage_right [ν.IsAddHaarMeasure] (hf : Measurable f)
    (hs : ∀ᵐ x ∂μ, x ∈ realLie hp.adapted.space) (hi : AdInvariant hp.adapted.space μ)
    (k : C.compactGroup) (m : compactFix C P) :
    planeAverage hp μ ν f (k*m.val) = planeAverage hp μ ν f k := by
  have h := lintegral_map (planePoint_inner hp ν hf k)
    (groupConj_measurable (stabilizerMiddle hp m)) (μ := μ)
  rw [hi] at h
  exact (lintegral_congr_ae (hs.mono fun _ hy ↦ planeAverage_shift hp ν hf k m hy)).trans h.symm

theorem planeAverage_flag [ν.IsAddHaarMeasure] (hf : Measurable f)
    (hs : ∀ᵐ x ∂μ, x ∈ realLie hp.adapted.space) (hi : AdInvariant hp.adapted.space μ)
    (k l : C.compactGroup) (he : P.map k.val.toLinearMap = P.map l.val.toLinearMap) :
    planeAverage hp μ ν f k = planeAverage hp μ ν f l := by
  have h : k⁻¹ * l ∈ compactFix C P := (map_eq P k.val l.val).mp he
  have hw := planeAverage_right hp μ ν hf hs hi k ⟨_,h⟩
  change planeAverage hp μ ν f (k*(k⁻¹*l)) = _ at hw
  rw [mul_inv_cancel_left] at hw
  exact hw.symm

end BMSZ.Theory.WavefrontRow.Incidence.Germs
