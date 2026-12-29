import CombUnipotent.Symmetric.MarkedLogEntries

/-! # The local inverse of the exponential lift including the phase coordinate -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Filter Topology Det

variable {n : ℕ} {x : Marked n} {u : Bool} {w : Fin n → ℤ}

theorem values_one (x : Marked n) (u : Bool) :
    values (1 : x.torus u) = 1 := rfl

theorem phase_continuous (x : Marked n) : Continuous (phase x) :=
  Units.continuous_val.comp (continuous_snd.comp continuous_subtypeVal)

theorem Det.ne_other_lift (x : Marked n) :
    ∀ᶠ g : x.detCover in 𝓝 1, phase x g ≠ -expLog 1 (values (project x g)) := by
  have he : ContinuousAt (fun g : x.detCover ↦ expLog 1 (values (project x g))) 1 := by
    have h : ContinuousAt (expLog (1 : Fin n → ℤ)) (values (project x 1)) := by
      rw [map_one, values_one]
      exact (expLog_contDiff 1).continuousAt
    exact h.comp (f := values ∘ project x) ((x.values_continuous true).comp x.project_continuous).continuousAt
  apply ((phase_continuous x).continuousAt.ne_iff_eventually_ne he.neg).mp
  rw [map_one]
  change (1 : ℂ) ≠ -expLog (1 : Fin n → ℤ) 1
  rw [expLog_one]
  norm_num

theorem Det.local_lift (x : Marked n) :
    ∀ᶠ g : x.detCover in 𝓝 1, ∃ h : RightEntries (project x g), g = up (logEntries h) := by
  have hp : Tendsto (project x) (𝓝 1) (𝓝 1) := by
    simpa using (x.project_continuous.continuousAt (x := 1)).tendsto
  filter_upwards [hp.eventually (right_entries_nhds x true), Det.ne_other_lift x] with g h hn
  refine ⟨h, ?_⟩
  have hz : project x g = project x (up (logEntries h)) := (ray_logEntries h).symm
  rcases Det.fiber hz with e | e
  · exact e
  · exfalso
    apply hn
    calc
      phase x g = phase x (deck x) * phase x (up (logEntries h)) := by
        exact (congrArg (phase x) e).trans (map_mul _ _ _)
      _ = -expLog 1 (values (project x g)) := by
        change (-1 : ℂ) * expLog 1 (values (project x g)) = _
        rw [neg_one_mul]

theorem HasWeight.local_formula {χ : x.torus u →* ℂ} (h : HasWeight χ w) :
    ⇑χ =ᶠ[𝓝 1] fun z ↦ expLog w (values z) := by
  filter_upwards [right_entries_nhds x u] with z hz
  exact (congrArg χ (ray_logEntries hz).symm).trans ((weight_iff χ w).mp h (logEntries hz))

theorem Det.HasLiftWeight.local_formula {χ : x.detCover →* ℂ} (h : HasLiftWeight χ w) :
    ⇑χ =ᶠ[𝓝 1] fun g ↦ expLog w (values (project x g)) := by
  filter_upwards [Det.local_lift x] with g hg
  obtain ⟨hz, he⟩ := hg
  exact (congrArg χ he).trans ((lift_weight_iff χ w).mp h (logEntries hz))

end BMSZ.Counting.Symmetric.Marked
