import CombUnipotent.LeviExtension.InducedCoverLine
import CombUnipotent.LeviExtension.InducedCoverModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H M E W κ : Type} [Group H] [Monoid M] [AddCommGroup E] [Module ℝ E]
  [Fintype κ] [DecidableEq κ]

/-- The power lift has the original projection. -/
theorem radical_power_project (ρ : H →* M) (d : ℕ) (hd : 0 < d) (n : E → M) (h0 : n 0 = 1) (hl : ∀ (x : E) (r t : ℝ), n (r • x) * n (t • x) = n ((r + t) • x)) (s : E → H) (hs : ∀ x, ρ (s x) = n x) (x : E) : ρ (radicalPower s d x) = n x := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  unfold radicalPower
  rw [map_pow, hs, radical_power_line n h0 hl ((d : ℝ)⁻¹ • x) d,
    smul_inv_smul₀ (ne_of_gt hdR)]

end BMSZ.Theory.LeviExtension
