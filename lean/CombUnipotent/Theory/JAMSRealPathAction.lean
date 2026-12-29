import CombUnipotent.Theory.JAMSRealVelocities

/-! # Scalar derivatives of the enveloping action on every real path -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.OpenCell.Compact
open scoped Matrix.Norms.Operator
open BMSZ.Theory

theorem differentiates_of_real {G : Type} [Group G] [TopologicalSpace G] {M : Type} [NormedRing M]
    [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] {f : Family} {n : ℕ} {R : Type} [LieRing R]
    [LieAlgebra ℝ R] {m : G → Mat n} (T : G →* M) (r : M →ₗ[ℝ] Mat n) (hm : ∀ g, m g = r (T g)) (i
    : R →+ f.Lie n) (v : R → M) (hv : ∀ x, (i x).val = r (v x)) {X : Action G} (d : R →ₗ⁅ℝ⁆
    Module.End ℂ X.V) (h : ∀ c : ℝ → G, Direction c → ∃ x : R, HasDerivAt (T ∘ c) (v x) 0 ∧ ∀ (u :
    X.V) (L : X.V →L[ℂ] ℂ), HasDerivAt (fun t ↦ L (X.act (c t) u)) (L (d x u)) 0) {D : f.U n →ₐ[ℂ]
    Module.End ℂ X.V} (hD : ∀ x, D (ι ℂ (i x)) = d x) :
    Differentiates m X D := by
  intro c hc
  obtain ⟨x, hx, htest⟩ := h c hc
  refine ⟨i x, ?_, ?_⟩
  · rw [hv x]
    exact matrix_entries_velocity T r hm hx
  · intro u L
    rw [hD x]
    exact htest u L

end BMSZ.Theory.Paper.JAMS.Family
