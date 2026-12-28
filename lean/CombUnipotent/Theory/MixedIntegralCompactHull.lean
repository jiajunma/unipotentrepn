import CombUnipotent.Theory.MixedIntegralWeights

/-! # Exact quadrature for the image of a compact space -/

noncomputable section
namespace BMSZ.Theory.MixedIntegral.Quadrature
open Set MeasureTheory
open scoped Classical

variable {K E : Type} [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : K → E}

omit [TopologicalSpace K] [CompactSpace K] in
theorem finite_support {y : E} (hy : y ∈ convexHull ℝ (Set.range f)) :
    ∃ n : ℕ, n ≤ Module.finrank ℝ E + 1 ∧ ∃ (w : Fin n → ℝ) (p : Fin n → K),
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • f (p i) = y := by
  obtain ⟨ι,t,z,w,hz,ha,hp,hw,h⟩ := eq_pos_convex_span_of_mem_convexHull hy
  have hc := ha.card_le_finrank_succ.trans (Nat.add_le_add_right
    (Submodule.finrank_le (vectorSpan ℝ (Set.range z))) 1)
  choose x hx using fun i ↦ hz (Set.mem_range_self i)
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι,hc,w ∘ e,x ∘ e,fun i ↦ hp _,(e.sum_comp w).trans hw,?_⟩
  simp only [Function.comp_apply,hx]
  exact (e.sum_comp (fun i ↦ w i • z i)).trans h

theorem compact_hull (hf : Continuous f) :
    IsCompact (convexHull ℝ (Set.range f)) := by
  let I := Set.Iic (Module.finrank ℝ E + 1)
  have h : convexHull ℝ (Set.range f) = ⋃ n ∈ I, sums f n := by
    ext y
    simp only [Set.mem_iUnion]
    constructor
    · intro hy
      obtain ⟨n,hn,w,p,hw,ht,h⟩ := finite_support hy
      exact ⟨n,hn,(w,p),⟨⟨fun i ↦ (hw i).le,ht⟩,Set.mem_univ _⟩,h⟩
    rintro ⟨n,_,h⟩
    exact sums_in f n h
  rw [h]
  exact (Set.finite_Iic _).isCompact_biUnion fun n _ ↦ compact_sums _ hf n

end BMSZ.Theory.MixedIntegral.Quadrature
