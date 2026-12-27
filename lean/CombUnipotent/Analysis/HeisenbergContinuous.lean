import CombUnipotent.Analysis.HeisenbergHilbert

/-!
# Strong continuity in L²

The proof uses continuity of pairings on Schwartz vectors, the unitarity
proved by the change of variables, and density.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real Finset MeasureTheory Filter
open scoped Topology

variable {l : ℕ} {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]

def bound (u : Model l) := SchwartzMap.seminorm ℝ 0 0 u

theorem rho_bound (a : Point l) (u : Model l) (x : Coord l) :
    ‖rho a u x‖ ≤ bound u := by
  rw [rho_apply,norm_mul,norm_chi,one_mul]
  exact SchwartzMap.norm_le_seminorm ℝ u _

theorem test_continuous (u v : Model l) (f : X → Coord l → ℂ)
    (h₁ : ∀ t, Continuous (f t)) (h₂ : ∀ x, Continuous (fun t ↦ f t x))
    (h : ∀ t x, ‖f t x‖ ≤ bound u) :
    Continuous (fun t ↦ ∫ x, f t x * star (v x)) := by
  refine continuous_of_dominated (fun t ↦ ((h₁ t).mul v.continuous.star).aestronglyMeasurable)
    ?_ ((v.integrable (μ := volume)).norm.const_mul (bound u))
    (Eventually.of_forall fun x ↦ (h₂ x).mul continuous_const)
  intro t
  filter_upwards with x
  rw [norm_mul,norm_star]
  exact mul_le_mul_of_nonneg_right (h t x) (norm_nonneg _)

theorem rho_test (a : X → Point l) (hq : Continuous (fun t ↦ (a t).q))
    (hp : Continuous (fun t ↦ (a t).p)) (hz : Continuous (fun t ↦ (a t).z)) (u v : Model l) :
    Continuous (fun t ↦ pairing (rho (a t) u) v) := by
  apply test_continuous u v (fun t x ↦ rho (a t) u x)
    (fun t ↦ (rho (a t) u).continuous) _ (fun t ↦ rho_bound (a t) u)
  intro x
  simp_rw [rho_apply,chi,phase,dot]
  have := u.continuous
  fun_prop

theorem scale_test (u v : Model l) : Continuous (fun w ↦ pairing (scale w u) v) := by
  have h := test_continuous u v (fun w x ↦ u (dilate w x))
    (fun w ↦ u.continuous.comp (coordEquiv w).continuous)
    (fun x ↦ u.continuous.comp (show Continuous (fun w ↦ dilate w x) by unfold dilate; fun_prop))
    (fun _ _ ↦ SchwartzMap.norm_le_seminorm ℝ u _)
  simp_rw [pairing,scale_apply,mul_assoc,integral_const_mul]
  exact (show Continuous (factor (l := l)) by unfold factor; fun_prop).mul h

omit [FirstCountableTopology X] in
theorem wave_continuous (A : X → Model l →L[ℂ] Model l)
    (h : ∀ u v, Continuous (fun t ↦ pairing (A t u) v))
    (hn : ∀ t u, pairing (A t u) (A t u) = pairing u u)
    (u : Model l) : Continuous (fun t ↦ wave (A t u)) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have hd : Continuous (fun s ↦ dist (wave (A t u)) (wave (A s u)) ^ 2) := by
    have hinner : Continuous (fun s ↦ inner ℂ (wave (A t u)) (wave (A s u))) := by
      change Continuous (fun s ↦ inner ℂ ((A t u).toLp 2 volume) ((A s u).toLp 2 volume))
      simp_rw [inner_eq]
      exact h u (A t u)
    simp_rw [dist_eq_norm,norm_sub_sq (𝕜 := ℂ),wave_norm,hn]
    exact (continuous_const.sub (continuous_const.mul hinner.re)).add continuous_const
  have hh := hd.sqrt.tendsto t
  simp only [Real.sqrt_sq dist_nonneg,dist_self,Real.sqrt_zero,zero_pow (by decide : 2 ≠ 0)] at hh
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [dist_comm] using hh)

omit [FirstCountableTopology X] in
theorem dense_continuous (A : X → Hilbert l ≃ₗᵢ[ℂ] Hilbert l)
    (h : ∀ u, Continuous (fun t ↦ A t (wave u))) (z : Hilbert l) :
    Continuous (fun t ↦ A t z) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨u,hu⟩ := wave_dense.exists_dist_lt z (show 0 < ε/3 by linarith)
  have hv := Metric.tendsto_nhds.mp ((h u).tendsto t) (ε/3) (by linarith)
  filter_upwards [hv] with s hs
  refine (dist_triangle4 (A s z) (A s (wave u)) (A t (wave u)) (A t z)).trans_lt ?_
  rw [(A s).isometry.dist_eq,(A t).isometry.dist_eq,dist_comm (wave u)]
  linarith


theorem strong_rho (a : X → Point l) (hq : Continuous (fun t ↦ (a t).q))
    (hp : Continuous (fun t ↦ (a t).p)) (hz : Continuous (fun t ↦ (a t).z)) (z : Hilbert l) :
    Continuous fun t ↦ unitaryRho (a t) z := by
  apply dense_continuous (fun t ↦ unitaryRho (a t)) _ z
  intro u
  simp only [unitaryRho_wave]
  exact wave_continuous (fun t ↦ rho (a t)) (rho_test a hq hp hz)
    (fun t v ↦ rho_unitary (a t) v v) u

theorem strong_scale (z : Hilbert l) : Continuous fun w ↦ unitaryScale w z := by
  apply dense_continuous unitaryScale _ z
  intro u
  simp only [unitaryScale_wave]
  exact wave_continuous scale scale_test (fun w v ↦ scale_unitary w v v) u

end BMSZ.Analysis.Heisenberg
