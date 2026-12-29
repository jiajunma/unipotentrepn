import CombUnipotent.Theory.JAMSVelocityConjugacy

/-! # The Lie bracket on vectors from weak derivatives -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.OpenCell.Compact
open scoped Matrix.Norms.Operator
open BMSZ.Theory
open BMSZ.Theory.InducedUnitary BMSZ.Theory.GoodOscillator

theorem velocity_operator_bracket {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] (T : G →* M) (V :
    Submodule ℝ M) (hr : ∀ g, T g - T g⁻¹ ∈ V) (he : Exponentials T V) {X : Action G}
    [PolynormableSpace ℂ X.V] (A : V →ₗ[ℝ] (X.V →L[ℂ] X.V)) (hA : ∀ (x : V) (c : ℝ → G), Direction
    c → HasDerivAt (T ∘ c) x.val 0 → PathOperator X c (A x)) (x y : V) (u : X.V) :
    A (matrixCommutator T V hr he x y) u = A x (A y u) - A y (A x u) := by
  letI : SeparatingDual ℂ X.V := BMSZ.Analysis.SectionTen.Moment.separating
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  obtain ⟨c, hc, hx⟩ := matrix_velocity_lift T V he x
  have hu := hA x c hc hx
  have e := differentiating_apply A L
    (matrix_adjoint_derivative T V hr he hc (X := x) hx y)
    (u := fun t ↦ X.act (c t) u) (hu u)
  simp only [velocity_operator_conjugate T V hr he A hA, hc.zero,
    matrix_adjoint_one, map_one] at e
  rw [map_sub]
  exact eq_sub_of_add_eq (e.unique (hu (A y u) L))

end BMSZ.Theory.Paper.JAMS.Family
