import CombUnipotent.Theory.WavefrontFourierAbsolute

/-! # Interchanging the compact and diagonal variables -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

variable {E K N : Type} [MeasurableSpace E] [MeasurableSpace K] [MeasurableSpace N]
    {η : Measure E} {κ : Measure K} {ν : Measure N} [SFinite η] [SFinite κ] [SFinite ν]

def switchFactors : (K × E × N) ≃ᵐ (E × K × N) :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl N)).trans
      MeasurableEquiv.prodAssoc)

theorem switch_preserving :
    MeasurePreserving switchFactors (κ.prod (η.prod ν)) (η.prod (κ.prod ν)) := by
  have h : MeasurePreserving Prod.swap (κ.prod η) (η.prod κ) := Measure.measurePreserving_swap
  exact (measurePreserving_prodAssoc η κ ν).comp
    ((h.prod (MeasurePreserving.id ν)).comp (measurePreserving_prodAssoc κ η ν).symm)

theorem switch_integral {f : E × K × N → ℂ} (hf : Integrable f (η.prod (κ.prod ν))) :
    (∫ x, (∫ p, f (x,p) ∂κ.prod ν) ∂η) =
    (∫ k, (∫ p, f (p.1,k,p.2) ∂η.prod ν) ∂κ) := by
  have h := switch_preserving (η := η) (κ := κ) (ν := ν)
  have hi := (h.integrable_comp hf.aestronglyMeasurable).mpr hf
  refine (integral_prod _ hf).symm.trans ?_
  exact (h.integral_comp' f).symm.trans (integral_prod _ hi)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
