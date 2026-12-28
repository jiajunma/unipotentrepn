import CombUnipotent.Theory.GoodIntegralSupportBound

/-! # Smoothness in the uniform norm for families with locally uniform support -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Filter Topology Metric BoundedContinuousFunction
open scoped Classical ContDiff

namespace Directional.Schwartz

variable {X P Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace P] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → P → Y}

variable {T : X → P →ᵇ Y} {D : X → P →ᵇ X →L[ℝ] Y}
  {L : (P →ᵇ X →L[ℝ] Y) →L[ℝ] X →L[ℝ] P →ᵇ Y}

theorem Parameter.has_derivative (hf : Parameter f) (hs : UniformSupport f)
    (hT : ∀ x p, T x p = f x p) (hD : ∀ x p, D x p = partialMap f x p)
    (hL : ∀ F x p, L F x p = F p x) (x : X) : HasFDerivAt T (L (D x)) x := by
  have hc := hf.derive.continuous hs.derive hD
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,hr'⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x)) ε hε
  filter_upwards [ball_mem_nhds x hr] with y hy
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro p
  let F (z : X) := f z p - D x p z
  have hd (z : X) : HasFDerivAt F (D z p - D x p) z := by
    rw [hD z p]
    exact ((hf.point p).differentiable (by simp) z).hasFDerivAt.sub (D x p).hasFDerivAt
  have hb (z : X) (hz : z ∈ ball x r) : ‖fderiv ℝ F z‖ ≤ ε := by
    rw [(hd z).fderiv]
    have he : ‖D z - D x‖ ≤ ε := by
      have h' := hr' (mem_ball.mp hz)
      rw [dist_eq_norm] at h'
      exact h'.le
    exact ((D z - D x).norm_coe_le_norm p).trans he
  have hm := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hd z).differentiableAt) hb (mem_ball_self hr) hy
  change ‖T y p - T x p - L (D x) (y-x) p‖ ≤ ε * ‖y-x‖
  unfold F at hm
  rw [hT,hT,hL,map_sub,sub_sub_sub_comm]
  exact hm

theorem Parameter.order (hf : Parameter f) (hs : UniformSupport f)
    (hT : ∀ x p, T x p = f x p) (n : ℕ) : ContDiff ℝ n T := by
  induction n generalizing Y with
  | zero => exact contDiff_zero.mpr (hf.continuous hs hT)
  | succ n ih =>
    obtain ⟨D,hD⟩ := hf.derive.represent hs.derive
    obtain ⟨L,hL⟩ := flip_parameter (X := X) (P := P) (Y := Y)
    have hd := hf.has_derivative hs hT hD hL
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x ↦ (hd x).differentiableAt,by simp,?_⟩
    have e : fderiv ℝ T = L ∘ D := funext fun x ↦ (hd x).fderiv
    have hl : ContDiff ℝ (n : ℕ∞ω) L := by apply ContinuousLinearMap.contDiff
    rw [e]
    exact hl.comp (ih hf.derive hs.derive hD)

theorem Parameter.uniform (hf : Parameter f) (hs : UniformSupport f) :
    ∃ T : X → P →ᵇ Y, ContDiff ℝ ∞ T ∧ ∀ x p, T x p = f x p := by
  obtain ⟨T,hT⟩ := hf.represent hs
  exact ⟨T,contDiff_infty.mpr (hf.order hs hT),hT⟩

end Directional.Schwartz

end BMSZ.Theory.GoodIntegral
