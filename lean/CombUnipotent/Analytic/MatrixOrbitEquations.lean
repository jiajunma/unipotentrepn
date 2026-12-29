import CombUnipotent.Analytic.MatrixAutomorphismSign
import CombUnipotent.Analytic.UnitNeutralTests
import CombUnipotent.Analytic.ReferenceTransport
import CombUnipotent.Analytic.UnitLieMap

/-! # The represented-orbit test and holomorphic invariance -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
open scoped Matrix.Norms.Operator

theorem matrix_orbit_criterion {n : ℕ} {O : Set (Matrix (Fin n) (Fin n) ℂ)} {x e f : Matrix (Fin n)
    (Fin n) ℂ} (r : Represents (unitData (Matrix (Fin n) (Fin n) ℂ)) O x e f) (u : (Matrix (Fin n)
    (Fin n) ℂ)ˣ) (d : Fin n → ℂ) (hx : x = unitAdj (Matrix (Fin n) (Fin n) ℂ) u (Matrix.diagonal d)) :
    AnalyticOrbit (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n) O ↔ ∀ i, ∃ k : ℤ, d i - ((n : ℂ) - 1) = 2 * (k : ℂ) := by
  have h :
      AnalyticOrbit (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n) O ↔
        AnalyticallyEven (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n) x := by
    rw [unit_orbit_equation matrix_principal_generators r, unit_even_equation,
      and_iff_right (show SemisimpleElement x from neutral_span r.1)]
  rw [h, hx, matrix_conjugate_even u d]

theorem matrix_analytic_orbit_invariant {n : ℕ} (σ : (Matrix (Fin n) (Fin n) ℂ)ˣ ≃* (Matrix (Fin n)
    (Fin n) ℂ)ˣ) (A : Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (h : UnitDerivative σ.toMonoidHom A) (O : Set (Matrix (Fin n) (Fin n) ℂ)) :
    AnalyticOrbit (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n) (A '' O) ↔ AnalyticOrbit (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n) O := by
  let D := unitData (Matrix (Fin n) (Fin n) ℂ)
  let B := unitAutLie σ A h
  have hc : ExpCompatible D D σ.toMonoidHom B.toLieHom.toLinearMap :=
    unit_hom_exp σ.toMonoidHom A h
  exact orbit_neutral_transport D D σ B hc (p := matrixPrincipal n)
    (q := matrixPrincipal n) (matrix_principal_fixed σ) O

theorem matrix_analytic_integral_invariant {n : ℕ} (σ : (Matrix (Fin n)
    (Fin n) ℂ)ˣ ≃* (Matrix (Fin n) (Fin n) ℂ)ˣ) (A : Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n)
    (Fin n) ℂ) (h : UnitDerivative σ.toMonoidHom A) (x : Matrix (Fin n) (Fin n) ℂ) :
    AnalyticallyIntegral (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n) (A x) ↔ AnalyticallyIntegral (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n) x := by
  let D := unitData (Matrix (Fin n) (Fin n) ℂ)
  let B := unitAutLie σ A h
  have hc : ExpCompatible D D σ.toMonoidHom B.toLieHom.toLinearMap :=
    unit_hom_exp σ.toMonoidHom A h
  exact integral_reference_transport D D σ.toMonoidHom B hc σ.injective
    (p := matrixPrincipal n) (q := matrixPrincipal n) (matrix_principal_fixed σ) x

end BMSZ.Counting.Analytic
