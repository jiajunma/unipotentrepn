import CombUnipotent.Theory.JAMSRealVelocities

/-! # Spanning and differentiation on all original paths -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.OpenCell.Compact
open scoped Matrix.Norms.Operator

theorem real_velocity_span {G : Type} [Group G] [TopologicalSpace G] {M : Type} [NormedRing M]
    [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] {f : Family} {n : ℕ} {R : Type} [LieRing R] {m : G
    → Mat n} (T : G →* M) (r : M →ₗ[ℝ] Mat n) (hm : ∀ g, m g = r (T g)) (i : R →+ f.Lie n) (v : R →
    M) (hv : ∀ x, (i x).val = r (v x)) (hi : Function.Bijective (pairExpansion i)) (hl : ∀ x, ∃ c :
    ℝ → G, Direction c ∧ HasDerivAt (T ∘ c) (v x) 0) :
    spansLie f m := by
  apply real_directions_span i hi.surjective
  intro x
  obtain ⟨c, hc, hx⟩ := hl x
  refine ⟨c, hc, ?_⟩
  rw [hv x]
  exact matrix_entries_velocity T r hm hx

end BMSZ.Theory.Paper.JAMS.Family
