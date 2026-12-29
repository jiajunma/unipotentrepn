import CombUnipotent.Theory.JAMSScalarVelocities

/-! # The unique continuous operator for every velocity, real-linear in the velocity -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.OpenCell.Compact
open scoped Matrix.Norms.Operator
open BMSZ.Theory
open BMSZ.Theory.InducedUnitary BMSZ.Theory.GoodOscillator

theorem velocity_linear_operator {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T1Space G] {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] (T : G →* M)
    (V : Submodule ℝ M) (ht : Continuous T) (hk : {g | T g = 1}.Finite) (hr : ∀ g, T g - T g⁻¹ ∈ V)
    (he : Exponentials T V) (hl : ∀ x : V, ∃ c : ℝ → G, Direction c ∧ HasDerivAt (T ∘ c) x.val 0)
    {X : Action G} [PolynormableSpace ℂ X.V] (hs : ∀ u, Continuous fun g ↦ X.act g u) (hw : ∀ c : ℝ
    → G, Direction c → ∃ D : X.V →L[ℂ] X.V, PathOperator X c D) :
    ∃! A : V →ₗ[ℝ] (X.V →L[ℂ] X.V), ∀ (x : V) (c : ℝ → G), Direction c → HasDerivAt (T ∘ c)
      x.val 0 → PathOperator X c (A x) := by
  obtain ⟨D, hD⟩ := velocity_choices (X := X) T V hl hw
  have htest : ∀ (u : X.V) (L : X.V →L[ℂ] ℂ), ∃ F : M →L[ℝ] ℂ,
      (∀ x : V, L (D x u) = F x.val) ∧
      (∀ (x : V) (c : ℝ → G), Direction c →
        HasDerivAt (T ∘ c) x.val 0 →
        HasDerivAt (fun t ↦ L (X.act (c t) u)) (F x.val) 0) := by
    intro u L
    obtain ⟨F, hF⟩ := velocity_functional (X := X) T V ht hk hr he hs hw u L
    refine ⟨F, ?_, hF⟩
    intro x
    obtain ⟨c, hc, hx, hP⟩ := hD x
    exact (hP u L).unique (hF x c hc hx)
  have ha : ∀ (u : X.V) (L : X.V →L[ℂ] ℂ),
      ∃ F : M →L[ℝ] ℂ, ∀ x : V, L (D x u) = F x.val := by
    intro u L
    obtain ⟨F, hF, _⟩ := htest u L
    exact ⟨F, hF⟩
  let A : V →ₗ[ℝ] (X.V →L[ℂ] X.V) :=
    { toFun := D
      map_add' := velocity_map_add (X := X) V D ha
      map_smul' := velocity_map_smul (X := X) V D ha }
  have hA : ∀ (x : V) (c : ℝ → G), Direction c →
      HasDerivAt (T ∘ c) x.val 0 → PathOperator X c (A x) := by
    intro x c hc hx u L
    obtain ⟨F, hEq, hF⟩ := htest u L
    change HasDerivAt (fun t ↦ L (X.act (c t) u)) (L (D x u)) 0
    rw [hEq x]
    exact hF x c hc hx
  exact ⟨A, hA, fun B hB ↦ velocity_linear_unique (X := X) T V hl B A hB hA⟩

end BMSZ.Theory.Paper.JAMS.Family
