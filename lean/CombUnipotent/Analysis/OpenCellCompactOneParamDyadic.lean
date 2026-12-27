import CombUnipotent.Analysis.OpenCellCompactCayleyInput

/-! # Extending local one-parameter groups by subdivision -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace OneParam
variable {G : Type*} [Group G] (v : ℝ → G)
  (h : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), v (z.1+z.2) = v z.1 * v z.2)

def part (x : ℝ) (n : ℕ) := x / 2^n

theorem shrink (x : ℝ) : Tendsto (part x) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

theorem half (x : ℝ) (n : ℕ) : part x (n+1) + part x (n+1) = part x n := by
  unfold part
  rw [pow_succ]
  ring

theorem nearby {P : ℝ → Prop} (hP : ∀ᶠ x in 𝓝 0, P x) :
    ∀ᶠ x in 𝓝 0, ∀ n, P (part x n) := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hP
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with x hx
  intro n
  apply h
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,part,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^n)]
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hx
  exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans_lt hx

def piece (x : ℝ) (n : ℕ) := v (part x n) ^ (2^n : ℕ)

include h in
theorem double : ∀ᶠ t in 𝓝 0, v (t+t) = v t*v t :=
  (show Tendsto (fun t : ℝ ↦ (t,t)) (𝓝 0) (𝓝 (0,0)) from
    (continuous_id.prodMk continuous_id).tendsto _).eventually h

theorem next (x : ℝ) (n : ℕ)
    (hd : v (part x (n+1) + part x (n+1)) = v (part x (n+1))*v (part x (n+1))) :
    piece v x (n+1) = piece v x n := by
  rw [half] at hd
  rw [piece,piece,pow_succ',pow_mul,sq,← hd]

include h in
theorem stabilize (x : ℝ) : ∃ g : G, ∀ᶠ n in atTop, piece v x n = g := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp ((shrink x).eventually (double v h))
  refine ⟨piece v x a,eventually_atTop.mpr ⟨a,?_⟩⟩
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (next v x n (ha _ (by omega))).trans ih
end OneParam
end Compact
end BMSZ.Analysis.OpenCell
