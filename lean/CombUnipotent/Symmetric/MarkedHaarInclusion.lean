import CombUnipotent.Symmetric.MarkedHaarSource
import CombUnipotent.Symmetric.MarkedHaarTransfer
import Mathlib.Topology.Algebra.GroupWithZero

/-! # Compact coordinate subgroups and their normalized Haar measures -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open MeasureTheory TopologicalSpace

theorem compact_haar (K : Type) [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] :
    ∃ dk : Measure K, IsProbabilityMeasure dk ∧ dk.IsOpenPosMeasure ∧ dk.IsMulRightInvariant :=
  ⟨Measure.haarMeasure (⊤ : PositiveCompacts K), top_haar_probability,
    inferInstance, right_of_left _⟩

theorem countable_units : SecondCountableTopology ℂˣ :=
  (Units.isEmbedding_val₀ (G₀ := ℂ)).secondCountableTopology

theorem countable_torus {n : ℕ} (x : Marked n) (u : Bool) :
    SecondCountableTopology (x.torus u) := by
  letI : SecondCountableTopology ℂˣ := countable_units
  change SecondCountableTopology (x.torus u : Set (Fin n → ℂˣ))
  infer_instance

theorem countable_cover {n : ℕ} (x : Marked n) :
    SecondCountableTopology x.detCover := by
  letI : SecondCountableTopology ℂˣ := countable_units
  letI : SecondCountableTopology (x.torus true) := countable_torus x true
  change SecondCountableTopology (x.detCover : Set (x.torus true × ℂˣ))
  infer_instance

variable {H G : Type} [CommGroup H] [Group G] [TopologicalSpace H] [TopologicalSpace G]
  [IsTopologicalGroup H] (e : H ≃* G) (hf : Continuous e) (hi : Continuous e.symm)
  (L : Subgroup H)
  (hm : IsGreatest {U : Subgroup H | IsCompact (U : Set H)} L)

include hf hi hm in
theorem compact_inclusion :
    IsMulCommutative G ∧ IsTopologicalGroup G ∧
    Function.Injective (e.toMonoidHom.comp L.subtype) ∧
    Continuous (e.toMonoidHom.comp L.subtype) ∧
    IsGreatest {U : Subgroup G | IsCompact (U : Set G)}
      (e.toMonoidHom.comp L.subtype).range := by
  rw [compact_range]
  exact ⟨commutative_target e, topological_target e hf hi, injective_compact_map e L,
    continuous_compact_map e hf L, greatest_compact_map e hf hi hm⟩

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
