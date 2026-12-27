import CombUnipotent.Analysis.SchwartzCompleteLimit

/-! # Completeness of the Schwartz topology over a real normed space -/

noncomputable section
namespace BMSZ.Analysis.SchwartzComplete
open Filter Topology

universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {f : ℕ → SchwartzMap E F} {g : E → F}

theorem smooth_and_weighted (h : CauchySeq f)
    (hg : TendstoUniformly (fun j x ↦ f j x) g atTop) (n : ℕ) :
    ContDiff ℝ n g ∧ ∀ (k : ℕ) (ε : ℝ), 0 < ε →
      ∀ᶠ i in atTop, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(f i) - g) x‖ ≤ ε := by
  induction n generalizing F with
  | zero =>
    refine ⟨?_,fun k ε hε ↦ ?_⟩
    · rw [Nat.cast_zero,contDiff_zero]
      exact hg.continuous (Eventually.of_forall fun i ↦ (f i).continuous).frequently
    · simp_rw [norm_iteratedFDeriv_zero]
      exact weighted_zero h hg.tendsto_at k hε
  | succ n ih =>
    obtain ⟨hd,hg'⟩ := derivative_limit h hg
    obtain ⟨hs,hw⟩ := ih (cauchy_derivative h) hg'
    refine ⟨?_,fun k ε hε ↦ ?_⟩
    · rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
      exact ⟨hd,fun he ↦ by simp at he,hs⟩
    · filter_upwards [hw k ε hε] with i hi x
      have he : fderiv ℝ (⇑(f i) - g) = ⇑(derivative f i) - fderiv ℝ g :=
        funext fun y ↦ fderiv_sub ((f i).differentiable y) (hd y)
      rw [← norm_iteratedFDeriv_fderiv,he]
      exact hi x

theorem uniform_derivatives (h : CauchySeq f)
    (hg : TendstoUniformly (fun j x ↦ f j x) g atTop) (n : ℕ) :
    TendstoUniformly (fun i ↦ iteratedFDeriv ℝ n (f i)) (iteratedFDeriv ℝ n g) atTop := by
  obtain ⟨hs,hw⟩ := smooth_and_weighted h hg n
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hw 0 _ (half_pos hε)] with i hi x
  have hf : ContDiff ℝ n (f i) := contDiff_infty.mp (f i).smooth' n
  have he := hi x
  rw [pow_zero,one_mul,iteratedFDeriv_sub_apply hf.contDiffAt hs.contDiffAt] at he
  rw [dist_comm,dist_eq_norm]
  exact he.trans_lt (half_lt_self hε)

theorem weighted_decay (h : CauchySeq f)
    (hg : TendstoUniformly (fun j x ↦ f j x) g atTop) (k n : ℕ) :
    ∃ C, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n g x‖ ≤ C := by
  obtain ⟨hs,hw⟩ := smooth_and_weighted h hg n
  obtain ⟨i,hi⟩ := (hw k 1 one_pos).exists
  refine ⟨SchwartzMap.seminorm ℝ k n (f i) + 1,fun x ↦ ?_⟩
  have hf : ContDiff ℝ n (f i) := contDiff_infty.mp (f i).smooth' n
  have he := hi x
  rw [iteratedFDeriv_sub_apply hf.contDiffAt hs.contDiffAt] at he
  have hm := norm_sub_le (iteratedFDeriv ℝ n (f i) x)
    (iteratedFDeriv ℝ n (f i) x - iteratedFDeriv ℝ n g x)
  rw [sub_sub_cancel] at hm
  exact (mul_le_mul_of_nonneg_left hm (pow_nonneg (norm_nonneg _) k)).trans
    ((mul_add _ _ _).le.trans (add_le_add (SchwartzMap.le_seminorm ℝ k n (f i) x) he))

theorem converges (h : CauchySeq f) : ∃ z, Tendsto f atTop (𝓝 z) := by
  obtain ⟨g,hg⟩ := uniform h
  let z : SchwartzMap E F := ⟨g,contDiff_infty.mpr (fun n ↦ (smooth_and_weighted h hg n).1),
    weighted_decay h hg⟩
  refine ⟨z,((schwartz_withSeminorms ℝ E F).tendsto_nhds f z).mpr ?_⟩
  rintro ⟨k,n⟩ ε hε
  filter_upwards [(smooth_and_weighted h hg n).2 k _ (half_pos hε)] with i hi
  exact (SchwartzMap.seminorm_le_bound ℝ k n (f i - z) (half_pos hε).le hi).trans_lt
    (half_lt_self hε)

/-- Completeness for the uniformity coming from the Schwartz seminorms. -/
instance completeSpace : CompleteSpace (SchwartzMap E F) := by
  have : (uniformity (SchwartzMap E F)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  exact UniformSpace.complete_of_cauchySeq_tendsto fun _ h ↦ converges h

end BMSZ.Analysis.SchwartzComplete
