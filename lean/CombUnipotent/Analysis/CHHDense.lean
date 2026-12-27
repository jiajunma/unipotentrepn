import CombUnipotent.Analysis.CHHDenseApprox

/-!
# Extending matrix inequalities from smoothed vectors in a dense submodule
-/

noncomputable section
namespace BMSZ.Analysis.Positive.CHH
open MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {D : Set G} [CompactSpace D] {r : ℕ}
  {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  {τ : Action G Q}

/-- No invariance of the dense submodule is required. The smoothing
kernels may be chosen independently on the diagonal, and zero elsewhere. -/
theorem dense (dg : Measure G) [dg.IsHaarMeasure]
    (hτ : ∀ z, Continuous fun g ↦ τ g z) (S : Submodule ℂ Q) (hd : Dense (S : Set Q))
    (L : DualTest D r)
    (hL : ∀ (v : Fin r → S) (f : Fin r → Fin r → G → ℂ), (∀ i, Good (f i)) →
      let w := fun i ↦ ∑ b, ∫ x, f i b x • τ x (v b) ∂dg
      (L (matrix D τ hτ w w)).re ≤ 0)
    (u : Fin r → Q) : (L (matrix D τ hτ u u)).re ≤ 0 := by
  let K := {z : Fin r → Q | (L (matrix D τ hτ z z)).re ≤ 0}
  have hc : IsClosed K := isClosed_le
    (Complex.continuous_re.comp (L.continuous.comp (matrix_continuous hτ))) continuous_const
  change u ∈ K
  rw [← hc.closure_eq,Metric.mem_closure_iff]
  intro ε he
  have hv (i : Fin r) : ∃ v : S, dist (u i) v < ε/2 := by
    obtain ⟨x,hx,h⟩ := Metric.mem_closure_iff.mp (hd (u i)) _ (half_pos he)
    exact ⟨⟨x,hx⟩,h⟩
  choose v hv using hv
  choose φ hφ hK hdist using fun i ↦ approximate_one hτ dg (v i) (half_pos he)
  let f := fun (i j : Fin r) ↦ if j = i then φ i else (0 : G → ℂ)
  have hf (i : Fin r) : Good (f i) := by
    intro j
    by_cases h : j = i
    · rw [show f i j = φ i from ite_eq_left h]
      exact ⟨hφ i,hK i⟩
    · rw [show f i j = 0 from ite_eq_right h]
      exact ⟨continuous_const,HasCompactSupport.zero⟩
  let w := fun i ↦ ∑ b, ∫ x, f i b x • τ x (v b) ∂dg
  refine ⟨w,hL v f hf,(dist_pi_lt_iff he).mpr fun i ↦ ?_⟩
  refine lt_of_le_of_lt (dist_triangle _ (v i : Q) _) ?_
  have heq : w i = ∫ x, φ i x • τ x (v i) ∂dg := by
    unfold w
    rw [Finset.sum_eq_single i]
    · simp [f]
    · intro j _ h
      simp [f,h]
    · simp
  rw [heq,dist_comm (v i : Q),dist_eq_norm (∫ x, φ i x • τ x (v i) ∂dg)]
  exact lt_of_lt_of_eq (add_lt_add_of_lt_of_le (hv i) (hdist i)) (add_halves ε)

end BMSZ.Analysis.Positive.CHH
