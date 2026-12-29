import CombUnipotent.Theory.JAMSVelocityBracket

/-! # Real Lie operators realizing every path of a finite kernel chart -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.OpenCell.Compact
open scoped Matrix.Norms.Operator
open BMSZ.Theory
open BMSZ.Theory.InducedUnitary BMSZ.Theory.GoodOscillator

theorem matrix_real_action {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T1Space G] {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] (T : G →* M)
    (V : Submodule ℝ M) (ht : Continuous T) (hk : {g | T g = 1}.Finite) (hr : ∀ g, T g - T g⁻¹ ∈ V)
    (he : Exponentials T V) {X : Action G} [PolynormableSpace ℂ X.V] (hs : ∀ u, Continuous fun g ↦
    X.act g u) (hw : ∀ c : ℝ → G, Direction c → ∃ D : X.V →L[ℂ] X.V, PathOperator X c D) :
    ∃ d : matrixRealLie T V hr he →ₗ⁅ℝ⁆ Module.End ℂ X.V, ∀ c : ℝ → G, Direction c → ∃ x :
      matrixRealLie T V hr he, HasDerivAt (T ∘ c) x.val 0 ∧ ∀ (u : X.V) (L : X.V →L[ℂ] ℂ),
      HasDerivAt (fun t ↦ L (X.act (c t) u)) (L (d x u)) 0 := by
  obtain ⟨A, hA, -⟩ :=
    velocity_linear_operator (X := X) T V ht hk hr he (matrix_velocity_lift T V he) hs hw
  let toV : matrixRealLie T V hr he → V := fun x => ⟨x.val, x.property⟩
  let d : matrixRealLie T V hr he →ₗ⁅ℝ⁆ Module.End ℂ X.V :=
    { toFun := fun x => (A (toV x)).toLinearMap
      map_add' := by
        intro x y
        exact congrArg ContinuousLinearMap.toLinearMap (map_add A (toV x) (toV y))
      map_smul' := by
        intro r x
        exact congrArg ContinuousLinearMap.toLinearMap (map_smul A r (toV x))
      map_lie' := by
        intro x y
        exact LinearMap.ext
          (velocity_operator_bracket T V hr he A hA (toV x) (toV y)) }
  refine ⟨d, ?_⟩
  intro c hc
  obtain ⟨x, hx⟩ := matrix_velocity_exists T V ht hr hc
  exact ⟨⟨x.val, x.property⟩, hx, hA x c hc hx⟩

end BMSZ.Theory.Paper.JAMS.Family
