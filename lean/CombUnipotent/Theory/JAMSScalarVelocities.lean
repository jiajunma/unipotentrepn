import CombUnipotent.Theory.JAMSVelocityCoefficients

/-! # Scalar velocity functionals and the operators on realizing paths -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.OpenCell.Compact
open scoped Matrix.Norms.Operator
open BMSZ.Theory
open BMSZ.Theory.InducedUnitary BMSZ.Theory.GoodOscillator

theorem velocity_functional {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T1Space G] {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] (T : G →* M)
    (V : Submodule ℝ M) (ht : Continuous T) (hk : {g | T g = 1}.Finite) (hr : ∀ g, T g - T g⁻¹ ∈ V)
    (he : Exponentials T V) {X : Action G} (hs : ∀ u, Continuous fun g ↦ X.act g u) (hw : ∀ c : ℝ →
    G, Direction c → ∃ D : X.V →L[ℂ] X.V, PathOperator X c D) (u : X.V) (L : X.V →L[ℂ] ℂ) :
    ∃ F : M →L[ℝ] ℂ, ∀ (x : V) (c : ℝ → G), Direction c → HasDerivAt (T ∘ c) x.val 0 →
      HasDerivAt (fun t ↦ L (X.act (c t) u)) (F x.val) 0 := by
  obtain ⟨F, hF⟩ := GoodOscillator.tangents T V ht hk hr he _ (velocity_coefficient hs hw u L)
  refine ⟨F, ?_⟩
  intro x c hc hx
  exact hF c hc.zero hc.cont.continuousAt x.val hx

theorem velocity_choices {G : Type} [Group G] [TopologicalSpace G] {M : Type} [NormedRing M]
    [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] (T : G →* M) (V : Submodule ℝ M) (hl : ∀ x : V, ∃ c
    : ℝ → G, Direction c ∧ HasDerivAt (T ∘ c) x.val 0) {X : Action G} (hw : ∀ c : ℝ → G, Direction
    c → ∃ D : X.V →L[ℂ] X.V, PathOperator X c D) :
    ∃ A : V → (X.V →L[ℂ] X.V), ∀ x : V, ∃ c : ℝ → G, Direction c ∧ HasDerivAt (T ∘ c) x.val 0 ∧
      PathOperator X c (A x) := by
  classical
  have h : ∀ x : V, ∃ D : X.V →L[ℂ] X.V, ∃ c : ℝ → G, Direction c ∧ HasDerivAt (T ∘ c) x.val 0 ∧ PathOperator X c D := by
    intro x
    obtain ⟨c, hc, hx⟩ := hl x
    obtain ⟨D, hD⟩ := hw c hc
    exact ⟨D, c, hc, hx, hD⟩
  exact ⟨fun x => (h x).choose, fun x => (h x).choose_spec⟩

theorem velocity_linear_unique {G : Type} [Group G] [TopologicalSpace G] {M : Type} [NormedRing M]
    [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] (T : G →* M) (V : Submodule ℝ M) (hl : ∀ x : V, ∃ c
    : ℝ → G, Direction c ∧ HasDerivAt (T ∘ c) x.val 0) {X : Action G} [PolynormableSpace ℂ X.V] (A
    B : V →ₗ[ℝ] (X.V →L[ℂ] X.V)) (ha : ∀ (x : V) (c : ℝ → G), Direction c → HasDerivAt (T ∘ c)
    x.val 0 → PathOperator X c (A x)) (hb : ∀ (x : V) (c : ℝ → G), Direction c → HasDerivAt (T ∘ c)
    x.val 0 → PathOperator X c (B x)) :
    A = B := by
  apply LinearMap.ext
  intro x
  obtain ⟨c, hc, hx⟩ := hl x
  exact path_operator_unique (ha x c hc hx) (hb x c hc hx)

end BMSZ.Theory.Paper.JAMS.Family
