import CombUnipotent.Theory.JAMSLeadingLimits

/-! # Continuous linearity and both equations of the boundary form -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo

open Filter Topology

variable {V : Type} [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [ContinuousSMul ℂ V] [BarrelledSpace ℂ V] [SeparatingDual ℂ V]
  (A : ℝ → V →L[ℂ] V) (H K E F : Module.End ℂ V)
  (l : V →L[ℂ] ℂ) (z : ℂ)

/-- The normalization is made before taking a limit of continuous linear
maps, so continuity on the full space follows from uniform boundedness. -/
theorem form_of_limits (ha : WeakFlow A H) (r : ℝ → ℂ) (f : V → ℂ)
    (hne : ∃ v, f v ≠ 0)
    (hy : ∀ v, Tendsto (fun t ↦ r t * shifted A l v t) atTop (𝓝 (f v)))
    (hd : ∀ v, Tendsto (fun t ↦ r t * shiftedD A H l v t) atTop (𝓝 0))
    (hf : ∀ v, Tendsto (fun t ↦ r t * shifted A l (F v) t) atTop (𝓝 0)) :
    ∃ L : V →L[ℂ] ℂ, (∃ v, L v ≠ 0) ∧ (∀ v, L (F v) = 0) ∧
      (∀ v, L (H v) = -L v) ∧
      ∀ t v, L (A t v) = (Real.exp (-t) : ℂ) * L v := by
  let B : ℝ → V →L[ℂ] ℂ := fun t ↦ r t • radialForm A l t
  obtain ⟨L, hL⟩ := continuous_limit_form B f hy
  have ht (v : V) : Tendsto (fun t ↦ B t v) atTop (𝓝 (L v)) := by
    rw [hL]
    exact hy v
  have hh (v : V) : L (H v) = -L v := by
    apply leading_relation _ _ _ _ (ht v) (ht (H v))
    change Tendsto (fun t ↦ r t * shifted A l v t + r t * shifted A l (H v) t)
      atTop (𝓝 0)
    simpa only [shiftedD, mul_add] using hd v
  refine ⟨L, ?_, limit_kills_lower B L F ht hf, hh, fun t v ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hne
    exact ⟨v, by rwa [hL]⟩
  · have hd' (s : ℝ) : HasDerivAt (fun x ↦ L (A x v)) (-L (A s v)) s := by
      rw [← hh]
      exact weak_left ha v L s
    have h := integrate_diagonal _ hd' t
    rwa [ha.1] at h

theorem form_of_mode (ha : WeakFlow A H) (hr : RootIdentities A H K E F)
    (hl : ∀ v, l (K v) = z * l v)
    (hg : ∃ a : ℝ, ∀ v, ExpBound a (shifted A l v))
    (w : V) (hw : K w = z • w) (hne : l w ≠ 0) :
    ∃ L : V →L[ℂ] ℂ, (∃ v, L v ≠ 0) ∧ (∀ v, L (F v) = 0) ∧
      (∀ v, L (H v) = -L v) ∧
      ∀ t v, L (A t v) = (Real.exp (-t) : ℂ) * L v := by
  obtain ⟨a, c, hn, hd, hy⟩ := leading_limits A H K E F l z ha hr hl hg w hw hne
  obtain ⟨r, f, he, h₁, h₂, h₃⟩ := normalize F _ _ a c w hn hd hy
    (lower_tends A H K E F l z ha hr hl hg)
  exact form_of_limits A H F l ha r f he h₁ h₂ h₃

theorem matched_derivative (R : ℝ → V →L[ℂ] V) (hk : WeakFlow R K)
    (w : V) (hw : ∀ t, R t w = Complex.exp ((t : ℂ) * z) • w)
    (hl : ∀ t v, l (R t v) = Complex.exp ((t : ℂ) * z) * l v) :
    K w = z • w ∧ ∀ v, l (K v) = z * l v := by
  constructor
  · apply dual_separates_mode K w z
    intro L
    have hd := hk.2.2 w L
    simp only [hw, map_smul, smul_eq_mul] at hd
    exact hd.unique (character_derivative_zero z (L w))
  · intro v
    have hd := hk.2.2 v l
    simp only [hl] at hd
    exact hd.unique (character_derivative_zero z (l v))

end BMSZ.Theory.Paper.JAMS.RankTwo
