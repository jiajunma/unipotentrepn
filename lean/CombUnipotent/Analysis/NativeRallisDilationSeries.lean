import CombUnipotent.Analysis.OpenCellClosureSlopes

/-! # Series of lifts controlled by continuous seminorms -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Dilation
open Filter Topology MeasureTheory
open scoped Classical

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [UniformSpace X]
  [IsUniformAddGroup X] [PolynormableSpace ℂ X] [CompleteSpace X]

def psum {V : Type*} [AddCommMonoid V] (u : ℕ → V) (n : ℕ) := ∑ i ∈ Finset.range n, u i

omit [UniformSpace X] [IsUniformAddGroup X] [PolynormableSpace ℂ X] [CompleteSpace X] in
theorem partial_bound (u : ℕ → X) (p : Seminorm ℂ X) {n m : ℕ} (h : m ≤ n) :
    p (psum u n - psum u m) ≤ psum (p ∘ u) n - psum (p ∘ u) m := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    simp only [psum,Finset.sum_range_succ,add_sub_right_comm _ (u n),
      add_sub_right_comm _ ((p ∘ u) n)]
    exact (map_add_le_add p _ _).trans (add_le_add_left ih _)

theorem convergent (u : ℕ → X)
    (h : ∀ p : Seminorm ℂ X, Continuous p → Summable (p ∘ u)) :
    ∃ x, Tendsto (psum u) atTop (𝓝 x) := by
  apply cauchySeq_tendsto_of_complete
  rw [cauchySeq_iff_tendsto,uniformity_eq_comap_nhds_zero_swapped,tendsto_comap_iff,
    (PolynormableSpace.withSeminorms ℂ X).tendsto_nhds]
  rintro ⟨p,hp⟩ ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp
    (h p hp).hasSum.tendsto_sum_nat.cauchySeq ε hε
  filter_upwards [eventually_ge_atTop (N,N)] with z hz
  simp only [Function.comp_apply,Prod.map_fst,Prod.map_snd,sub_zero]
  have lt (i j : ℕ) (hi : N ≤ i) (hj : N ≤ j) (hij : j ≤ i) :
      p (psum u i - psum u j) < ε := by
    apply (partial_bound u p hij).trans_lt
    exact (le_abs_self _).trans_lt (by simpa only [Real.dist_eq,psum] using hN i hi j hj)
  rcases le_total z.2 z.1 with he | he
  · exact lt z.1 z.2 hz.1 hz.2 he
  rw [← neg_sub,map_neg_eq_map]
  exact lt z.2 z.1 hz.2 hz.1 he

end BMSZ.Analysis.StarExact.Dilation
