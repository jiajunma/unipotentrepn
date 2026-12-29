import CombUnipotent.Theory.JAMSRadialEquations

/-! # The leading nonzero boundary coefficient on the given space -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo

open Filter Topology

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  (A : ℝ → V →L[ℂ] V) (H K E F : Module.End ℂ V)
  (l : V →L[ℂ] ℂ) (z : ℂ)
  (ha : WeakFlow A H) (hr : RootIdentities A H K E F)
  (hl : ∀ v, l (K v) = z * l v)
  (hg : ∃ a : ℝ, ∀ v, ExpBound a (shifted A l v))

include ha hr hl hg in
theorem lower_tends (v : V) : Tendsto (shifted A l (F v)) atTop (𝓝 0) := by
  obtain ⟨a, hx⟩ := hg
  obtain ⟨n, hn⟩ := exists_nat_ge a
  have hu := improve (shifted A l) (shiftedD A H l) E z
    (shifted_derivative A H l ha) (shifted_second A H K E F l z ha hr hl) n
    (fun u ↦ (hx u).mono (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hw (u : V) (c : ℝ) (hc : 2 ≤ c) :
      Tendsto (fun t ↦ (Real.exp (-c * t) : ℂ) * shifted A l u t) atTop (𝓝 0) := by
    obtain ⟨C, hC, h⟩ := hu u
    have h' : ExpBound (1/2 - c) (fun t ↦ (Real.exp (-c * t) : ℂ) * shifted A l u t) :=
      ⟨C, hC, fun t ht ↦ weighted_shift _ _ _ t _ (h t ht)⟩
    exact (h'.mono (show 1/2 - c ≤ -(1 : ℝ) by linarith)).tends (by norm_num)
  refine (contracting_limit _ _ z (hw (E v) 4 (by norm_num)) (hw v 2 le_rfl)).congr'
    (.of_forall fun t ↦ ?_)
  rw [shifted_lower A H K E F l z hr hl, b_square, b]
  ring

include ha hr hl hg in
theorem leading_limits (w : V) (hw : K w = z • w) (hne : l w ≠ 0) :
    ∃ a c : V → ℂ, (a w ≠ 0 ∨ c w ≠ 0) ∧
      (∀ v, Tendsto (shiftedD A H l v) atTop (𝓝 (a v))) ∧
      ∀ v, Tendsto (fun t : ℝ ↦ shifted A l v t - (t : ℂ) * a v - c v) atTop (𝓝 0) := by
  choose a c h using asymptotic (shifted A l) (shiftedD A H l) E z
    (shifted_derivative A H l ha) (shifted_second A H K E F l z ha hr hl) hg
  refine ⟨a, c, ?_, fun v ↦ constant_limit _ _ ((h v).1.tends (by norm_num)),
    fun v ↦ (h v).2.tends (by norm_num)⟩
  apply boundary_nonzero z (shifted A l w) (shiftedD A H l w) _ _
    (shifted_derivative A H l ha w) _
    (shifted_mode A H K E F l z ha hr hl w hw) (h w).1 (h w).2
  simpa only [shifted, radial_apply, Real.exp_zero, Complex.ofReal_one, one_mul, ha.1]
    using hne

/-- Normalize by $1/t$ if some slope is nonzero. Otherwise retain the
constant coefficient. The normalization is common to all vectors. -/
theorem normalize (Y D : V → ℝ → ℂ) (a c : V → ℂ) (w : V)
    (hne : a w ≠ 0 ∨ c w ≠ 0) (hd : ∀ v, Tendsto (D v) atTop (𝓝 (a v)))
    (hy : ∀ v, Tendsto (fun t : ℝ ↦ Y v t - (t : ℂ) * a v - c v) atTop (𝓝 0))
    (hf : ∀ v, Tendsto (Y (F v)) atTop (𝓝 0)) :
    ∃ (r : ℝ → ℂ) (f : V → ℂ), (∃ v, f v ≠ 0) ∧
      (∀ v, Tendsto (fun t ↦ r t * Y v t) atTop (𝓝 (f v))) ∧
      (∀ v, Tendsto (fun t ↦ r t * D v t) atTop (𝓝 0)) ∧
      ∀ v, Tendsto (fun t ↦ r t * Y (F v) t) atTop (𝓝 0) := by
  by_cases h : ∃ v, a v ≠ 0
  · exact ⟨fun t ↦ (t : ℂ)⁻¹, a, h,
      fun v ↦ slope_limit _ _ _ inverse_time_limit (hy v),
      fun v ↦ slope_of_bounded _ _ inverse_time_limit (hd v),
      fun v ↦ slope_of_bounded _ _ inverse_time_limit (hf v)⟩
  push Not at h
  refine ⟨fun _ ↦ 1, c, ⟨w, hne.resolve_left (not_not.mpr (h w))⟩, ?_, ?_, ?_⟩
  · intro v
    simp only [one_mul]
    apply constant_limit
    simpa only [h v, mul_zero, sub_zero] using hy v
  · intro v
    simpa only [h v, one_mul] using hd v
  · simpa only [one_mul] using hf

end BMSZ.Theory.Paper.JAMS.RankTwo
