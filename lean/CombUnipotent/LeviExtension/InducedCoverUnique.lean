import CombUnipotent.LeviExtension.InducedCoverCompare
import CombUnipotent.LeviExtension.InducedCoverContinuous
import CombUnipotent.LeviExtension.InducedCoverProject
import CombUnipotent.LeviExtension.InducedCoverPoint
import CombUnipotent.LeviExtension.InducedCoverModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H M E W κ : Type} [Group H] [Monoid M] [AddCommGroup E] [Module ℝ E]
  [Fintype κ] [DecidableEq κ]

/-- The constructed lift is the only continuous lift based at the identity. -/
theorem radical_power_unique [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace E] [ContinuousSMul ℝ E] [PreconnectedSpace E] (ρ : H →* M) [DiscreteTopology {z : H // ρ z = 1}] (d : ℕ) (hd : 0 < d) (hc : ∀ z, ρ z = 1 → ∀ g, Commute z g) (he : ∀ z, ρ z = 1 → z ^ d = 1) (n : E → M) (h0 : n 0 = 1) (hl : ∀ (x : E) (r t : ℝ), n (r • x) * n (t • x) = n ((r + t) • x)) (s : E → H) (hs : ∀ x, ρ (s x) = n x) (hloc : ∀ a : E, ∃ f : E → H, ContinuousAt f a ∧ ∀ᶠ x in 𝓝 a, ρ (f x) = n x) (f : E → H) (hf : Continuous f) (h : ∀ x, ρ (f x) = n x) (ho : f 0 = 1) : f = radicalPower s d := by
  exact radical_power_compare ρ f (radicalPower s d) hf
    (radical_power_continuous ρ d hc he n s hs hloc)
    (fun x => (h x).trans (radical_power_project ρ d hd n h0 hl s hs x).symm)
    0 (ho.trans (radical_power_point ρ d he n h0 s hs).symm)

end BMSZ.Theory.LeviExtension
