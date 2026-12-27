import CombUnipotent.Analysis.OpenCellCompactIwasawaChange

/-! # Measurable representatives of the open orbit -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
namespace Modulus
variable {H Ω : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] [T1Space H]
  [TopologicalSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω]

theorem choose_compact {q : H → Ω} (hq : Continuous q)
    {C : Set H} (hc : IsCompact C) :
    ∃ f : Ω → H, Measurable f ∧ ∀ x ∈ q '' C, q (f x) = x := by
  by_cases hn : C.Nonempty
  · have : Nonempty C := hn.to_subtype
    have : CompactSpace C := isCompact_iff_compactSpace.mp hc
    let r : C → q '' C := fun x ↦ ⟨q x,Set.mem_image_of_mem _ x.prop⟩
    have hr : Continuous r := (hq.comp continuous_subtypeVal).subtype_mk _
    have ho : Function.Surjective r := by
      rintro ⟨_,⟨x,hx,rfl⟩⟩
      exact ⟨⟨x,hx⟩,rfl⟩
    obtain ⟨s,hs,he⟩ := Iwasawa.section_exists hr ho
    let D := q '' C
    let g : D → H := fun x ↦ s x
    have hg : Measurable g := measurable_subtypeVal.comp hs
    refine ⟨fun x ↦ if hx : x ∈ D then g ⟨x,hx⟩ else 1,
      hg.dite (g := fun _ ↦ 1) measurable_const (hc.image hq).measurableSet,?_⟩
    intro x hx
    simp only [D,dite_eq_left hx]
    exact congrArg Subtype.val (he ⟨x,hx⟩)
  · exact ⟨fun _ ↦ 1,measurable_const,by simp [Set.not_nonempty_iff_eq_empty.mp hn]⟩

theorem choose [SigmaCompactSpace H] {q : H → Ω} (hq : Continuous q) :
    ∃ f : Ω → H, Measurable f ∧ ∀ x ∈ Set.range q, q (f x) = x := by
  obtain ⟨C,hC,e⟩ := (isSigmaCompact_univ : IsSigmaCompact (Set.univ : Set H))
  choose s hs hd using fun n ↦ choose_compact hq (hC n)
  have em : Set.range q = ⋃ n, q '' C n := by
    rw [← Set.image_iUnion,e,Set.image_univ]
  have hm : MeasurableSet (Set.range q) :=
    em.symm ▸ MeasurableSet.iUnion fun n ↦ ((hC n).image hq).measurableSet
  let P := fun n x ↦ x ∈ q '' C n ∨ x ∉ Set.range q
  have hp (n) : MeasurableSet {x | P n x} := ((hC n).image hq).measurableSet.union hm.compl
  have ho (x) : ∃ n, P n x := by
    by_cases h : x ∈ Set.range q
    · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (em ▸ h)
      exact ⟨n,.inl hn⟩
    exact ⟨0,.inr h⟩
  refine ⟨_,Measurable.find hs hp ho,fun x hx ↦ ?_⟩
  exact hd _ _ ((show P _ x from Nat.find_spec (ho x)).resolve_right (not_not.mpr hx))

end Modulus
end Compact
end BMSZ.Analysis.OpenCell
