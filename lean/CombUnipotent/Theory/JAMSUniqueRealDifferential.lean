import CombUnipotent.Theory.JAMSRealPathTests
import CombUnipotent.Theory.JAMSRealPathAction

/-! # Existence and uniqueness of the differential from a real Lie action -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.OpenCell.Compact
open scoped Matrix.Norms.Operator
open BMSZ.Theory

theorem unique_differential_of_real {G : Type} [Group G] [TopologicalSpace G] {M : Type}
    [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] {f : Family} {n : ℕ} {R : Type}
    [LieRing R] [LieAlgebra ℝ R] {m : G → Mat n} (T : G →* M) (r : M →ₗ[ℝ] Mat n) (hm : ∀ g, m g =
    r (T g)) (i : R →+ f.Lie n) (v : R → M) (hv : ∀ x, (i x).val = r (v x)) (hi :
    Function.Bijective (pairExpansion i)) (his : ∀ (a : ℝ) (x : R), i (a • x) = (a : ℂ) • i x) (hib
    : ∀ x y : R, i ⁅x,y⁆ = ⁅i x,i y⁆) (hl : ∀ x, ∃ c : ℝ → G, Direction c ∧ HasDerivAt (T ∘ c) (v
    x) 0) {X : Action G} [PolynormableSpace ℂ X.V] (d : R →ₗ⁅ℝ⁆ Module.End ℂ X.V) (h : ∀ c : ℝ → G,
    Direction c → ∃ x : R, HasDerivAt (T ∘ c) (v x) 0 ∧ ∀ (u : X.V) (L : X.V →L[ℂ] ℂ), HasDerivAt
    (fun t ↦ L (X.act (c t) u)) (L (d x u)) 0) :
    ∃! D : f.U n →ₐ[ℂ] Module.End ℂ X.V, Differentiates m X D := by
  obtain ⟨D, hD, _⟩ := extend_real_action i hi his hib d
  have h0 : Differentiates m X D :=
    differentiates_of_real T r hm i v hv d h hD
  refine ⟨D, h0, ?_⟩
  intro E hE
  exact differential_unique hE h0 (real_velocity_span T r hm i v hv hi hl)

end BMSZ.Theory.Paper.JAMS.Family
