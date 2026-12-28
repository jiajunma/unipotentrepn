import CombUnipotent.Theory.WavefrontKKSOrbital

/-! # A maximal-rank obstruction to local finiteness -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ENNReal

variable {E : Type} [TopologicalSpace E] [MeasurableSpace E] {μ : Measure E}

def FiniteAt (μ : Measure E) (x : E) : Prop := ∃ U ∈ 𝓝 x, μ U < ∞

theorem compact_finite_of_finiteAt {K : Set E} (hk : IsCompact K)
    (h : ∀ x ∈ K, FiniteAt μ x) : μ K < ∞ := by
  have hf (x : E) : ∃ U ∈ 𝓝 x, x ∈ K → μ U < ∞ := by
    by_cases hx : x ∈ K
    · obtain ⟨U,hu,hm⟩ := h x hx
      exact ⟨U,hu,fun _ ↦ hm⟩
    exact ⟨Set.univ,univ_mem,fun hx' ↦ (hx hx').elim⟩
  choose U hu hm using hf
  obtain ⟨s,hs,hk'⟩ := hk.elim_nhds_subcover U (fun x _ ↦ hu x)
  exact lt_of_le_of_lt ((measure_mono hk').trans (measure_biUnion_finset_le s U))
    (ENNReal.sum_lt_top.mpr fun i hi ↦ hm i (hs i hi))

theorem finite_of_rank (μ : Measure E) (r : E → ℕ) {d : ℕ} (hr : ∀ x, r x ≤ d)
    (h : ∀ x, (∀ y, r x < r y → FiniteAt μ y) → FiniteAt μ x) :
    IsFiniteMeasureOnCompacts μ := by
  constructor
  intro K hk
  apply compact_finite_of_finiteAt hk
  intro x _
  by_contra hx
  let P (n : ℕ) := ∃ y, ¬FiniteAt μ y ∧ r y = n
  obtain ⟨y,hy,he⟩ := Nat.findGreatest_spec (P := P) (hr x) ⟨x,hx,rfl⟩
  apply hy (h y ?_)
  intro z hz
  by_contra hz'
  rw [he] at hz
  exact Nat.findGreatest_is_greatest hz (hr z) ⟨z,hz',rfl⟩

theorem finiteAt_outside {S : Set E} (hm : ∀ᵐ x ∂μ, x ∈ S)
    {x : E} (hx : x ∉ closure S) : FiniteAt μ x := by
  refine ⟨(closure S)ᶜ,isClosed_closure.isOpen_compl.mem_nhds hx,?_⟩
  have h₀ : μ (closure S)ᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr
    (subset_closure (s := S))) hm
  rw [h₀]
  exact ENNReal.zero_lt_top

end BMSZ.Theory.WavefrontRow.Incidence.Germs
