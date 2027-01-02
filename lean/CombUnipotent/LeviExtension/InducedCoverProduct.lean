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

/-- The continuous lift preserves the whole product law. -/
theorem radical_power_product [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace E] [ContinuousSMul ℝ E] [PreconnectedSpace E] (ρ : H →* M) [DiscreteTopology {z : H // ρ z = 1}] (d : ℕ) (hd : 0 < d) (hc : ∀ z, ρ z = 1 → ∀ g, Commute z g) (he : ∀ z, ρ z = 1 → z ^ d = 1) (n : E → M) (h0 : n 0 = 1) (hl : ∀ (x : E) (r t : ℝ), n (r • x) * n (t • x) = n ((r + t) • x)) (s : E → H) (hs : ∀ x, ρ (s x) = n x) (hloc : ∀ a : E, ∃ f : E → H, ContinuousAt f a ∧ ∀ᶠ x in 𝓝 a, ρ (f x) = n x) (m : E × E → E) (hm : Continuous m) (hm0 : m (0,0) = 0) (hmn : ∀ x y, n (m (x,y)) = n x * n y) (x y : E) : radicalPower s d (m (x,y)) = radicalPower s d x * radicalPower s d y := by
  have hL : Continuous (radicalPower s d) :=
    radical_power_continuous ρ d hc he n s hs hloc
  have hcmp :
      radicalPower s d ∘ m =
        (fun p : E × E => radicalPower s d p.1 * radicalPower s d p.2) :=
    radical_power_compare (W := E × E) ρ
      (radicalPower s d ∘ m)
      (fun p : E × E => radicalPower s d p.1 * radicalPower s d p.2)
      (hL.comp hm)
      ((hL.comp continuous_fst).mul (hL.comp continuous_snd))
      (by
        intro p
        change ρ (radicalPower s d (m p)) =
          ρ (radicalPower s d p.1 * radicalPower s d p.2)
        rw [map_mul,
          radical_power_project ρ d hd n h0 hl s hs (m p),
          radical_power_project ρ d hd n h0 hl s hs p.1,
          radical_power_project ρ d hd n h0 hl s hs p.2]
        exact hmn p.1 p.2)
      (0, 0)
      (by
        change radicalPower s d (m (0, 0)) =
          radicalPower s d 0 * radicalPower s d 0
        simp only [hm0, radical_power_point ρ d he n h0 s hs, one_mul])
  exact congrFun hcmp (x, y)

end BMSZ.Theory.LeviExtension
