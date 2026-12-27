import CombUnipotent.Analysis.PrincipalWittDerivatives

/-! # Strong continuity in the full Schwartz topology -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat.Pullback
open Filter Topology

variable {T E : Type*} [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (L : T → E ≃L[ℝ] E) (u : SchwartzMap E ℂ)

theorem compact_bound {F : Type*} [NormedAddCommGroup F] (f : T → E → F)
    (hf : Continuous (fun p : T × E ↦ f p.1 p.2)) (t : T) (k : ℕ) (R δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ s in 𝓝 t, ∀ x ∈ Metric.closedBall (0 : E) R, ‖x‖^k * ‖f s x - f t x‖ < δ := by
  apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
  intro y _
  have ht : Continuous (fun p : T × E ↦ f t p.2) :=
    hf.comp ((continuous_const (y := t)).prodMk (continuous_snd (X := T)))
  have hw : Continuous (fun p : T × E ↦ ‖p.2‖^k * ‖f p.1 p.2 - f t p.2‖) :=
    (continuous_snd.norm.pow _).mul (hf.sub ht).norm
  exact (isOpen_lt hw (continuous_const (y := δ))).mem_nhds (x := (t,y)) (by simp [hδ])

theorem strong (h : Continuous (fun t ↦ (L t).toContinuousLinearMap))
    (h' : Continuous (fun t ↦ (L t).symm.toContinuousLinearMap)) :
    Continuous (family L u) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  refine ((schwartz_withSeminorms ℝ E ℂ).tendsto_nhds (family L u) (family L u t)).mpr ?_
  rintro ⟨k,n⟩ ε hε
  let f (s : T) (x : E) := iteratedFDeriv ℝ n (family L u s) x
  obtain ⟨C,hC⟩ := local_bound L u h h' t (k+1) n
  let δ := ε/2
  have hδ : 0 < δ := half_pos hε
  let R := (C+C)/δ
  have hu := compact_bound f (deriv_continuous L u h n) t k R δ hδ
  filter_upwards [hu,hC] with s hs hb
  refine (SchwartzMap.seminorm_le_bound ℝ k n (family L u s - family L u t) hδ.le ?_).trans_lt
    (half_lt_self hε)
  intro x
  change ‖x‖^k * ‖iteratedFDeriv ℝ n (⇑(family L u s) - ⇑(family L u t)) x‖ ≤ δ
  rw [iteratedFDeriv_sub_apply ((family L u s).smooth n).contDiffAt
    ((family L u t).smooth n).contDiffAt]
  by_cases hx : x ∈ Metric.closedBall (0 : E) R
  · exact (hs x hx).le
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hx
  have he : C+C < ‖x‖ * δ := (div_lt_iff₀ hδ).mp hx
  have hw : ‖x‖ * (‖x‖^k * ‖f s x - f t x‖) < ‖x‖ * δ := by
    rw [← mul_assoc,← pow_succ']
    refine lt_of_le_of_lt ?_ he
    refine le_trans ?_ (add_le_add (hb x) (hC.self_of_nhds x))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
  exact (lt_of_mul_lt_mul_left hw (norm_nonneg x)).le

theorem strong_of_pointwise
    (h : ∀ x, Continuous (fun t ↦ L t x))
    (h' : ∀ x, Continuous (fun t ↦ (L t).symm x)) :
    Continuous (family L u) :=
  strong L u (continuous_clm_apply.mpr h) (continuous_clm_apply.mpr h')

end BMSZ.Analysis.Principal.Model.QMat.Pullback
