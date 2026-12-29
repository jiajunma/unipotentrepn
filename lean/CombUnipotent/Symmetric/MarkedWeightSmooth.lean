import CombUnipotent.Symmetric.MarkedWeightCurve

/-! # Smooth local extensions on every component in the diagonal entries -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Filter Topology ContDiff Det

variable {n : ℕ} {x : Marked n} {u : Bool} {w : Fin n → ℤ}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Near every point the character agrees with a smooth complex function
of the entries of the projected matrix. -/
def EntrySmooth (p : G →* x.torus u) (χ : G →* ℂ) : Prop :=
  ∀ g, ∃ F : (Fin n → ℂ) → ℂ, ContDiffAt ℂ ∞ F (values (p g)) ∧
    ∀ᶠ y in 𝓝 g, χ y = F (values (p y))

theorem smooth_from_one (p : G →* x.torus u) {χ : G →* ℂ}
    (h : ⇑χ =ᶠ[𝓝 1] fun g ↦ expLog w (values (p g))) :
    EntrySmooth p χ := by
  intro g
  let A : (Fin n → ℂ) → (Fin n → ℂ) := fun z i ↦ values (p g⁻¹) i * z i
  have ha (y : G) : A (values (p y)) = values (p (g⁻¹ * y)) := by
    rw [map_mul]
    rfl
  refine ⟨fun z ↦ χ g * expLog w (A z), ?_, ?_⟩
  · have hd : ContDiffAt ℂ ∞ A (values (p g)) := by
      apply contDiffAt_pi.mpr
      intro i
      exact contDiffAt_const.mul (contDiffAt_apply ℂ (fun _ : Fin n ↦ ℂ) i _)
    have he : ContDiffAt ℂ ∞ (expLog w) (A (values (p g))) := by
      rw [ha, inv_mul_cancel, map_one, values_one]
      exact expLog_contDiff w
    exact contDiffAt_const.mul (he.comp _ hd)
  · have ht : Tendsto (fun y ↦ g⁻¹ * y) (𝓝 g) (𝓝 1) := by
      have hf : Continuous (fun y ↦ g⁻¹ * y) := continuous_const.mul continuous_id
      have he : Tendsto (fun y ↦ g⁻¹ * y) (𝓝 g) (𝓝 (g⁻¹ * g)) := hf.continuousAt
      rwa [inv_mul_cancel] at he
    filter_upwards [ht.eventually h] with y hy
    change χ (g⁻¹ * y) = expLog w (values (p (g⁻¹ * y))) at hy
    rw [ha, ← hy, ← map_mul, mul_inv_cancel_left]

omit [IsTopologicalGroup G] in
theorem EntrySmooth.continuous {p : G →* x.torus u} {χ : G →* ℂ}
    (h : EntrySmooth p χ) (hp : Continuous p) : Continuous χ := by
  apply continuous_iff_continuousAt.mpr
  intro g
  obtain ⟨F, hd, he⟩ := h g
  exact (hd.continuousAt.comp (f := values ∘ p) ((x.values_continuous u).comp hp).continuousAt).congr_of_eventuallyEq he

theorem HasWeight.smooth {χ : x.torus u →* ℂ} (h : HasWeight χ w) :
    EntrySmooth (.id _) χ := smooth_from_one _ h.local_formula

theorem HasWeight.continuous {χ : x.torus u →* ℂ} (h : HasWeight χ w) :
    Continuous χ := h.smooth.continuous continuous_id

theorem Det.HasLiftWeight.smooth {χ : x.detCover →* ℂ} (h : HasLiftWeight χ w) :
    EntrySmooth (project x) χ := smooth_from_one _ h.local_formula

theorem Det.HasLiftWeight.continuous {χ : x.detCover →* ℂ} (h : HasLiftWeight χ w) :
    Continuous χ := h.smooth.continuous x.project_continuous

end BMSZ.Counting.Symmetric.Marked
