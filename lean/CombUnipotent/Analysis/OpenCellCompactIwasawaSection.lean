import CombUnipotent.Analysis.OpenCellCompactOrbitActual

/-! # A Borel section of the compact flag projection -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace Iwasawa
variable {K Ω : Type*} [TopologicalSpace K] [T1Space K] [CompactSpace K]
  [TopologicalSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {q : K → Ω} {U : ℕ → Set K}

def shrink (q : K → Ω) (U : ℕ → Set K) (x : Ω) : ℕ → Set K
  | 0 => {k | q k = x}
  | n+1 => if (shrink q U x n ∩ (U n)ᶜ).Nonempty
    then shrink q U x n ∩ (U n)ᶜ else shrink q U x n

omit [TopologicalSpace K] [T1Space K] [CompactSpace K] [TopologicalSpace Ω]
  [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
theorem shrink_step (x : Ω) (n : ℕ) : shrink q U x (n+1) ⊆ shrink q U x n := by
  rw [shrink]
  split
  · exact Set.inter_subset_left
  · exact Set.Subset.rfl

omit [T1Space K] [CompactSpace K] [MeasurableSpace Ω] [BorelSpace Ω] in
theorem shrink_closed (hq : Continuous q) (hu : ∀ n, IsOpen (U n)) (x : Ω) (n : ℕ) :
    IsClosed (shrink q U x n) := by
  induction n with
  | zero => exact isClosed_eq hq continuous_const
  | succ n ih =>
    rw [shrink]
    split
    · exact ih.inter (hu n).isClosed_compl
    · exact ih

omit [T1Space K] in
theorem shrink_meas (hq : Continuous q) (hu : ∀ n, IsOpen (U n)) (n : ℕ) :
    ∀ C : Set K, IsClosed C → MeasurableSet {x | (shrink q U x n ∩ C).Nonempty} := by
  induction n with
  | zero =>
    intro C hC
    rw [show {x | (shrink q U x 0 ∩ C).Nonempty} = q '' C by
      ext x
      exact ⟨fun ⟨k,hk,h⟩ ↦ ⟨k,h,hk⟩,fun ⟨k,h,hk⟩ ↦ ⟨k,hk,h⟩⟩]
    exact (hC.isCompact.image hq).measurableSet
  | succ n ih =>
    intro C hC
    let S := {x | (shrink q U x n ∩ (U n)ᶜ).Nonempty}
    have hs : MeasurableSet S := ih _ (hu n).isClosed_compl
    have hm := (hs.inter (ih _ ((hu n).isClosed_compl.inter hC))).union
      (hs.compl.inter (ih _ hC))
    convert hm using 1
    ext x
    by_cases hx : x ∈ S <;> simp only [Set.mem_ofPred_eq,shrink] <;>
      simp only [S,Set.mem_ofPred_eq] at hx ⊢ <;> simp [hx,Set.inter_assoc]

omit [MeasurableSpace Ω] [BorelSpace Ω] in
theorem shrink_point (hq : Continuous q) (ho : Function.Surjective q)
    (hu : TopologicalSpace.IsTopologicalBasis (Set.range U)) (x : Ω) :
    ∃ k, (∀ n, k ∈ shrink q U x n) ∧
      ∀ t, (∀ n, t ∈ shrink q U x n) → t = k := by
  have hn (n) : (shrink q U x n).Nonempty := by
    induction n with
    | zero => exact ho x
    | succ n ih =>
      rw [shrink]
      split
      · assumption
      · exact ih
  have hc := shrink_closed hq (fun n ↦ hu.isOpen (Set.mem_range_self n)) x
  obtain ⟨k,hk⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    _ (shrink_step x) hn (hc 0).isCompact hc
  replace hk := Set.mem_iInter.mp hk
  refine ⟨k,hk,fun t ht ↦ ?_⟩
  by_contra h
  obtain ⟨_,⟨n,rfl⟩,htn,hn⟩ := hu.mem_nhds_iff.mp (isOpen_compl_singleton.mem_nhds
    (show t ∈ ({k} : Set K)ᶜ from h))
  have e : (shrink q U x n ∩ (U n)ᶜ).Nonempty := ⟨k,hk n,fun hk' ↦ hn hk' rfl⟩
  specialize ht (n+1)
  rw [shrink,ite_eq_left e] at ht
  exact ht.2 htn

theorem section_exists [SecondCountableTopology K] [Nonempty K] [MeasurableSpace K]
    [BorelSpace K] (hq : Continuous q) (ho : Function.Surjective q) :
    ∃ s : Ω → K, Measurable s ∧ ∀ x, q (s x) = x := by
  obtain ⟨V,hV,_,hb⟩ := TopologicalSpace.exists_countable_basis K
  obtain ⟨t,ht,_,_⟩ := hb.mem_nhds_iff.mp (univ_mem : Set.univ ∈ 𝓝 (Classical.arbitrary K))
  obtain ⟨U,rfl⟩ := hV.exists_eq_range ⟨t,ht⟩
  have hu := fun n ↦ hb.isOpen (Set.mem_range_self n)
  choose s hs hd using shrink_point hq ho hb
  refine ⟨s,measurable_of_isClosed ?_,fun x ↦ hs x 0⟩
  intro C hc
  rw [show s ⁻¹' C = ⋂ n, {x | (shrink q U x n ∩ C).Nonempty} by
    ext x
    rw [Set.mem_iInter]
    refine ⟨fun hx n ↦ ⟨s x,hs x n,hx⟩,fun hx ↦ ?_⟩
    have h (n) := (shrink_closed hq hu x n).inter hc
    obtain ⟨k,hk⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      _ (fun n ↦ Set.inter_subset_inter_left _ (shrink_step x n)) hx (h 0).isCompact h
    replace hk := Set.mem_iInter.mp hk
    change s x ∈ C
    exact (hd x k (fun n ↦ (hk n).1)) ▸ (hk 0).2]
  exact MeasurableSet.iInter fun n ↦ shrink_meas hq hu n _ hc

end Iwasawa
end Compact
end BMSZ.Analysis.OpenCell
