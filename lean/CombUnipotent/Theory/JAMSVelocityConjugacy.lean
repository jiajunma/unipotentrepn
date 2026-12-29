import CombUnipotent.Theory.JAMSMatrixAdjointDerivative
import CombUnipotent.Theory.JAMSPathIdentities
import CombUnipotent.Theory.JAMSLinearVelocity
import CombUnipotent.Theory.GoodOscillatorBracket

/-! # Conjugation of the real velocity operator on the original space -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.OpenCell.Compact
open scoped Matrix.Norms.Operator
open BMSZ.Theory
open BMSZ.Theory.InducedUnitary BMSZ.Theory.GoodOscillator

theorem velocity_operator_conjugate {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup
    G] {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] (T : G →* M) (V :
    Submodule ℝ M) (hr : ∀ g, T g - T g⁻¹ ∈ V) (he : Exponentials T V) {X : Action G}
    [PolynormableSpace ℂ X.V] (A : V →ₗ[ℝ] (X.V →L[ℂ] X.V)) (hA : ∀ (x : V) (c : ℝ → G), Direction
    c → HasDerivAt (T ∘ c) x.val 0 → PathOperator X c (A x)) (g : G) (x : V) (u : X.V) :
    A (matrixAdjoint T V hr he g x) (X.act g u) = X.act g (A x u) := by
  obtain ⟨c, hc, hx⟩ := matrix_velocity_lift T V he x
  have htest := hA (matrixAdjoint T V hr he g x) (fun t => g * c t * g⁻¹)
    (GoodOscillator.conjugate_direction g hc) (matrix_conjugate_velocity T hc hx g)
  have hconj := path_operator_conjugate (hA x c hc hx) g
  have heq := path_operator_unique htest hconj
  rw [heq]
  change X.act g (A x (X.act g⁻¹ (X.act g u))) = X.act g (A x u)
  have hcancel : X.act g⁻¹ (X.act g u) = u := by
    change (X.act g⁻¹ * X.act g) u = u
    rw [← map_mul, inv_mul_cancel, map_one] <;> rfl
  rw [hcancel]

end BMSZ.Theory.Paper.JAMS.Family
