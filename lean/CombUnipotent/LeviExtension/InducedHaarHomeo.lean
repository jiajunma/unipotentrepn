import CombUnipotent.Analysis.OpenCellCompactIwasawaChange
import CombUnipotent.Theory.InducedUnitaryJacobian
import CombUnipotent.LeviExtension.InducedFactorUnique
import CombUnipotent.LeviExtension.InducedFactorChoose
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.Basic
import CombUnipotent.LeviExtension.InducedHaarTranslate

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory TopologicalSpace BMSZ.Analysis.OpenCell.Compact
open BMSZ.Analysis.OpenCell.Compact.Iwasawa BMSZ.Theory.InducedUnitary
open scoped Classical NNReal ENNReal

variable {G Ω : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  {Q K : Subgroup G} {p : G → Ω} {δ : G → ℝ≥0}

/-- Each continuous bijective translation on the compact gives a homeomorphism. -/
theorem slice_translation_homeomorphism [IsTopologicalGroup G] [T2Space G] [CompactSpace K] (c : G → K) (hc : Continuous c) (g : G) (hb : Function.Bijective (fun k : K => c ((k : G) * g))) : ∃ E : K ≃ₜ K, ∀ k : K, E k = c ((k : G) * g) := by
  let f : K → K := fun k => c ((k : G) * g)
  have hf : Continuous f := slice_compact_translate_continuous c hc g
  let e : K ≃ K := Equiv.ofBijective f hb
  have he : Continuous e := hf
  exact ⟨he.homeoOfEquivCompactToT2, fun k => rfl⟩

end BMSZ.Theory.LeviExtension
