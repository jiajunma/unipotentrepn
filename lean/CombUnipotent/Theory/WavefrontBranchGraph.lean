import CombUnipotent.Theory.WavefrontBranchOrbit

/-! # Closed graph with image in a compact set -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

open scoped ComplexInnerProductSpace

variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace H]

theorem continuous_of_compact_graph {Y : Type} [TopologicalSpace Y]
    {S : Set Y} (hS : IsCompact S) (f : H → Y) (hf : ∀ x, f x ∈ S)
    (hg : IsClosed {p : H × Y | p.2 = f p.1}) : Continuous f := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  apply continuous_iff_isClosed.mpr
  intro Z hZ
  have hc : IsClosed {p : H × S | p.2.val = f p.1} :=
    hg.preimage (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have he : f ⁻¹' Z = Prod.fst '' ({p : H × S | p.2.val = f p.1} ∩
      {p | p.2.val ∈ Z}) := by
    ext x
    constructor
    · exact fun hx ↦ ⟨(x,⟨f x,hf x⟩),⟨rfl,hx⟩,rfl⟩
    rintro ⟨p,⟨hp,hq⟩,rfl⟩
    change f p.1 ∈ Z
    rw [← show p.2.val = f p.1 from hp]
    exact hq
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (hc.inter
    (hZ.preimage (continuous_subtypeVal.comp continuous_snd)))

end BMSZ.Theory.WavefrontRow.Incidence.Germs
