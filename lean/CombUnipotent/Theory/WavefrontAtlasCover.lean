import CombUnipotent.Theory.WavefrontAtlasPatch

/-! # Identifying measures concentrated on a subset covered by chart images -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem measure_eq_local_images {E : Type} [TopologicalSpace E]
    [SecondCountableTopology E] [MeasurableSpace E]
    {S : Set E} {μ ν : Measure E} (hm : ∀ᵐ x ∂μ, x ∈ S) (hn : ∀ᵐ x ∂ν, x ∈ S)
    (h : ∀ x ∈ S, ∃ T : Set E, MeasurableSet T ∧ μ.restrict T = ν.restrict T ∧
      ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ T) : μ = ν := by
  by_cases hs : S.Nonempty
  · let : Nonempty S := hs.to_subtype
    choose T ht he hu using fun x : S ↦ h x.val x.prop
    let U (x : S) := interior {y | y ∈ S → y ∈ T x}
    have hc : S ⊆ ⋃ x : S, U x :=
      fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (hu ⟨x,hx⟩)⟩
    have hl : IsLindelof S := IsLindelof.of_coe
    obtain ⟨f,hf⟩ := hl.indexed_countable_subcover U (fun _ ↦ isOpen_interior) hc
    let B : ℕ → Set E := T ∘ f
    have hb : S ⊆ ⋃ n, B n := by
      intro x hx
      obtain ⟨n,hx'⟩ := Set.mem_iUnion.mp (hf hx)
      exact Set.mem_iUnion.mpr ⟨n,interior_subset hx' hx⟩
    have hB : ∀ i, MeasurableSet (disjointed B i) :=
      MeasurableSet.disjointed (fun i ↦ ht (f i))
    have hr (i : ℕ) : μ.restrict (disjointed B i) = ν.restrict (disjointed B i) := by
      have h' : μ.restrict (B i) = ν.restrict (B i) := he (f i)
      have hp := congrArg (fun m : Measure E ↦ m.restrict (disjointed B i)) h'
      simpa only [Measure.restrict_restrict (hB i),
        Set.inter_eq_self_of_subset_left (disjointed_subset B i)] using hp
    have hμ := Measure.restrict_eq_self_of_ae_mem (hm.mono fun _ hx ↦ hb hx)
    have hν := Measure.restrict_eq_self_of_ae_mem (hn.mono fun _ hx ↦ hb hx)
    rw [← hμ,← hν,← iUnion_disjointed,Measure.restrict_iUnion (disjoint_disjointed B) hB,
      Measure.restrict_iUnion (disjoint_disjointed B) hB]
    exact congrArg Measure.sum (funext hr)
  rw [← Measure.restrict_eq_self_of_ae_mem hm,← Measure.restrict_eq_self_of_ae_mem hn,
    Set.not_nonempty_iff_eq_empty.mp hs,Measure.restrict_empty,Measure.restrict_empty]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
