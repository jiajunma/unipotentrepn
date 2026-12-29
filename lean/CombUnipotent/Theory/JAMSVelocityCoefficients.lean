import CombUnipotent.Theory.JAMSPathExistence
import CombUnipotent.Theory.GoodOscillatorChart

/-! # Scalar orbit coefficients and the real-linear identities for continuous operators -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.OpenCell.Compact
open scoped Matrix.Norms.Operator
open BMSZ.Theory
open BMSZ.Theory.InducedUnitary BMSZ.Theory.GoodOscillator

theorem velocity_map_add {G : Type} [Group G] [TopologicalSpace G] {M : Type} [NormedRing M]
    [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] (V : Submodule ℝ M) {X : Action G}
    [PolynormableSpace ℂ X.V] (A : V → X.V →L[ℂ] X.V) (ha : ∀ (u : X.V) (L : X.V →L[ℂ] ℂ), ∃ F : M
    →L[ℝ] ℂ, ∀ x : V, L (A x u) = F x.val) (x y : V) :
    A (x+y) = A x + A y := by
  letI : SeparatingDual ℂ X.V := BMSZ.Analysis.SectionTen.Moment.separating
  apply ContinuousLinearMap.ext
  intro u
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  obtain ⟨F, hF⟩ := ha u L
  change L (A (x + y) u) = L (A x u + A y u)
  rw [map_add, hF (x + y), hF x, hF y, Submodule.coe_add, map_add]

theorem velocity_map_smul {G : Type} [Group G] [TopologicalSpace G] {M : Type} [NormedRing M]
    [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] (V : Submodule ℝ M) {X : Action G}
    [PolynormableSpace ℂ X.V] (A : V → X.V →L[ℂ] X.V) (ha : ∀ (u : X.V) (L : X.V →L[ℂ] ℂ), ∃ F : M
    →L[ℝ] ℂ, ∀ x : V, L (A x u) = F x.val) (r : ℝ) (x : V) :
    A (r • x) = r • A x := by
  apply ContinuousLinearMap.ext
  intro u
  letI : SeparatingDual ℂ X.V := BMSZ.Analysis.SectionTen.Moment.separating
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  obtain ⟨F, hF⟩ := ha u L
  have hleft : L (A (r • x) u) = r • L (A x u) := by
    calc
      L (A (r • x) u) = F ((r • x : V) : M) := hF (r • x)
      _ = F (r • (x : M)) := by simp
      _ = r • F (x : M) := map_smul F r (x : M)
      _ = r • L (A x u) := by rw [← hF x]
  have hright : L (r • A x u) = r • L (A x u) := by
    simpa using map_smul (L.restrictScalars ℝ) r (A x u)
  calc
    L (A (r • x) u) = r • L (A x u) := hleft
    _ = L (r • A x u) := hright.symm
    _ = L ((r • A x) u) := by simp

theorem velocity_coefficient {G : Type} [Group G] [TopologicalSpace G] {X : Action G} (hs : ∀ u,
    Continuous fun g ↦ X.act g u) (hw : ∀ c : ℝ → G, Direction c → ∃ D : X.V →L[ℂ] X.V,
    PathOperator X c D) (u : X.V) (L : X.V →L[ℂ] ℂ) :
    Extension.order {c | Direction c} (fun g ↦ L (X.act g u)) 1 := by
  refine ⟨L.continuous.comp (hs u), ?_⟩
  intro c hc
  obtain ⟨D, hD⟩ := hw c hc
  refine ⟨fun g ↦ L (X.act g (D u)), L.continuous.comp (hs (D u)), ?_⟩
  intro k
  simp only [map_mul]
  exact hD u (L.comp (operators X k))

end BMSZ.Theory.Paper.JAMS.Family
