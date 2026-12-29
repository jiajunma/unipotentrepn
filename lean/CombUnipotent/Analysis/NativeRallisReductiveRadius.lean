import CombUnipotent.Analysis.NativeRallisReductivePaths
import CombUnipotent.Analysis.StarGenerationRapid

/-! # Cartan length and exponential growth -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open MeasureTheory Filter Topology
open scoped Classical

variable {G : Type} [Group G] [TopologicalSpace G]

/-- A proper invariant distance from the base point of the symmetric
space, pulled back to the group. The last condition cuts a minimizing
segment at distance at most two from its endpoint. -/
structure Length (G : Type) [Group G] [TopologicalSpace G] where
  l : G → ℝ
  cont : Continuous l
  one : l 1 = 0
  nonneg : ∀ g, 0 ≤ l g
  symm : ∀ g, l g⁻¹ = l g
  triangle : ∀ g h, l (g*h) ≤ l g + l h
  proper : ∀ r, IsCompact {g | l g ≤ r}
  cut : ∀ g (r : ℝ), 0 ≤ r → l g ≤ r + 2 → ∃ a b, g = a * b ∧ l a ≤ r ∧ l b ≤ 2

namespace Length

variable (d : Length G)

def cost (g : G) : ℝ := Real.exp (d.l g)

theorem pos (g : G) : 0 < d.cost g := Real.exp_pos _

theorem lower (g : G) : 1 ≤ d.cost g := Real.one_le_exp_iff.mpr (d.nonneg _)

theorem continuous_cost : Continuous d.cost := d.cont.rexp

theorem mul (g h : G) : d.cost (g*h) ≤ d.cost g * d.cost h := by
  unfold cost
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (d.triangle _ _)

theorem inverse (g : G) : d.cost g⁻¹ = d.cost g := congrArg Real.exp (d.symm g)

theorem local_power {γ : ℝ → G} {L : ℝ} (h : ∀ t, d.l (γ t) ≤ L * |t|) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 0, d.cost (γ t) ^ m ≤ 1 + C * |t| := by
  have ha := (((hasDerivAt_id' (0:ℝ)).const_mul L).exp).pow m
  obtain ⟨C,hC⟩ := ha.isBigO_sub.bound
  have ht : Tendsto (fun t : ℝ ↦ |t|) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_abs.tendsto (0:ℝ))
  refine ⟨|C|,abs_nonneg _,?_⟩
  filter_upwards [ht.eventually hC] with t hb
  simp only [Pi.pow_apply,mul_zero,Real.exp_zero,sub_zero,one_pow,Real.norm_eq_abs,abs_abs] at hb
  have hs := (le_abs_self _).trans hb
  refine (pow_le_pow_left₀ (d.pos _).le (Real.exp_le_exp.mpr (h t)) m).trans ?_
  linarith [mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg t)]

end Length

end BMSZ.Analysis.OpenCell.Reductive
