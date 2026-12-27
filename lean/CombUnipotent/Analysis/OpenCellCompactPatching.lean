import CombUnipotent.Analysis.OpenCellCompactFiber

/-! # Uniform approximation of sections by compactly supported flag multipliers -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
variable {K Q Z : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  {z : K → Z}

private theorem patch_bound (x y w : Q) {c ε : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hx : c ≠ 0 → dist w x ≤ ε) (hy : c ≠ 1 → dist w y ≤ ε) :
    dist w (y + (c:ℂ) • (x-y)) ≤ ε := by
  by_cases h : c = 0
  · simpa [h] using hy (by simp [h])
  by_cases h' : c = 1
  · simpa [h'] using hx h
  rw [dist_eq_norm] at hx hy ⊢
  have e : w - (y + (c:ℂ) • (x-y)) =
      (c:ℂ) • (w-x) + ((1-c:ℝ):ℂ) • (w-y) := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,smul_sub,smul_sub,smul_sub]
    abel
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hc,
    Real.norm_of_nonneg (sub_nonneg.mpr hc')]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx h) hc)
    (mul_le_mul_of_nonneg_left (hy h') (sub_nonneg.mpr hc'))).trans_eq (by ring)

/-- No compatibility of chosen local approximating vectors is needed.
Each allowed scalar multiplier can be smooth with compact support. -/
theorem uniform_patch {D : Type*} [Nonempty D] (F : D → C(K,Q)) (f : C(K,Q)) (hz : Continuous z)
    (hd : ∀ x, DenseRange fun d ↦ F d x)
    (he : ∀ d x y, z x = z y → dist (f x) (F d x) = dist (f y) (F d y))
    (hm : ∀ d e, ∀ b : Z → ℝ, ContDiff ℝ ∞ b → HasCompactSupport b →
      ∃ a, ∀ x, F a x = F d x + (b (z x) : ℂ) • (F e x - F d x)) :
    f ∈ closure (Set.range F) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hl (k : K) : ∃ d : D, ∃ b : ContDiffBump (z k),
      ∀ x, b (z x) ≠ 0 → dist (f x) (F d x) ≤ ε/2 := by
    obtain ⟨d,h⟩ := (hd k).exists_dist_lt (f k) (half_pos hε)
    let S := {x | ε/2 ≤ dist (f x) (F d x)}
    have hc : IsCompact S := (isClosed_le continuous_const
      (f.continuous.dist (F d).continuous)).isCompact
    have hin : z k ∉ z '' S := by
      rintro ⟨y,hy,heq⟩
      exact h.not_ge ((he d y k heq) ▸ (show ε/2 ≤ dist (f y) (F d y) from hy))
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
      ((hc.image hz).isClosed.isOpen_compl.mem_nhds hin)
    let b : ContDiffBump (z k) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
    refine ⟨d,b,fun x hx ↦ ?_⟩
    by_contra! h'
    have h₁ : z x ∈ Function.support b := hx
    rw [b.support_eq] at h₁
    exact hb h₁ ⟨x,h'.le,rfl⟩
  choose d b hb using hl
  let B (k) := z ⁻¹' Metric.ball (z k) (b k).rIn
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover B
    (fun _ ↦ Metric.isOpen_ball.preimage hz) (fun x _ ↦ Set.mem_iUnion.mpr
      ⟨x,Metric.mem_ball_self (b x).rIn_pos⟩)
  have h (s : Finset K) : ∃ a, ∀ x, (∃ k ∈ s, x ∈ B k) → dist (f x) (F a x) ≤ ε/2 := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨Classical.choice (inferInstance : Nonempty D),by simp⟩
    | @insert k s hk ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨a',ha'⟩ := hm a (d k) (b k) (b k).contDiff (b k).hasCompactSupport
      refine ⟨a',fun x hx ↦ ?_⟩
      rw [ha']
      apply patch_bound _ _ _ (b k).nonneg (b k).le_one (hb k x)
      intro hn
      apply ha
      obtain ⟨t,ht,he⟩ := hx
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact (hn ((b t).one_of_mem_closedBall (Metric.ball_subset_closedBall he))).elim
      exact ⟨t,ht,he⟩
  obtain ⟨a,ha⟩ := h s
  refine ⟨F a,⟨a,rfl⟩,lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  apply (ContinuousMap.dist_le (half_pos hε).le).mpr
  intro x
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨h',h''⟩ := Set.mem_iUnion.mp hi
  exact ha x ⟨i,h',h''⟩

end Compact
end BMSZ.Analysis.OpenCell
