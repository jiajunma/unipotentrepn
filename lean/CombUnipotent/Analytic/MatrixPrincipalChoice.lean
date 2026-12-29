import CombUnipotent.Analytic.UnitOrbitGeometry
import CombUnipotent.Analytic.MatrixPrincipalOrbit
import CombUnipotent.Analytic.MatrixOrbitEquations
import CombUnipotent.Analytic.PrincipalGeometry
import CombUnipotent.Analytic.UnitPathConnected

/-! # Eliminating the principal reference on every general linear orbit -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting BMSZ.Orbit BMSZ.Orbit.StringSpace
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem matrix_principal_exponential {n : ℕ} {h e f : Matrix (Fin n) (Fin n) ℂ} (t : Triple h e f)
    (hm : MinimalCentralizer e) :
    neutralExp (unitData (Matrix (Fin n) (Fin n) ℂ)) h = (-1 : (Matrix (Fin n) (Fin n) ℂ)ˣ) ^
      (n+1) := by
  have he := unit_principal_value (matrix_unique_principal n) (matrix_principal_witness n) t hm
  exact he.trans (matrix_principal_unit (n := n))

theorem matrix_minimal_generators {n : ℕ} {h e f : Matrix (Fin n) (Fin n) ℂ} (t : Triple h e f)
    (hm : MinimalCentralizer e) :
    PrincipalGenerators h := by
  obtain ⟨g, _, hh⟩ := matrix_minimal_joint t hm
  let B : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Matrix (Fin n) (Fin n) ℂ :=
    { toLinearMap := (unitAdj (Matrix (Fin n) (Fin n) ℂ) g).toLinearMap
      map_lie' := fun {x y} => adjoint_unit_bracket g x y }
  let A := LieEquiv.ofBijective B
    (show Function.Bijective B from (unitAdj (Matrix (Fin n) (Fin n) ℂ) g).bijective)
  rw [hh]
  exact (generators_equiv A (matrixPrincipal n)).mpr matrix_principal_generators

theorem matrix_integral_choice {n : ℕ} {h e f : Matrix (Fin n) (Fin n) ℂ} (t : Triple h e f) (hm :
    MinimalCentralizer e) (a : Matrix (Fin n) (Fin n) ℂ) :
    AnalyticallyIntegral (unitData (Matrix (Fin n) (Fin n) ℂ)) h a ↔ AnalyticallyIntegral
      (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n) a := by
  exact unit_principal_integrality (matrix_unique_principal n) (matrix_principal_witness n) t hm a

theorem matrix_even_choice {n : ℕ} {h e f : Matrix (Fin n) (Fin n) ℂ} (t : Triple h e f) (hm :
    MinimalCentralizer e) (x : Matrix (Fin n) (Fin n) ℂ) :
    AnalyticallyEven (unitData (Matrix (Fin n) (Fin n) ℂ)) h x ↔ AnalyticallyEven (unitData
      (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n) x := by
  unfold AnalyticallyEven
  exact unit_principal_integrality (matrix_unique_principal n) (matrix_principal_witness n) t hm _

theorem matrix_orbit_choice {n : ℕ} {h e f : Matrix (Fin n) (Fin n) ℂ} (t : Triple h e f) (hm :
    MinimalCentralizer e) (O : Set (Matrix (Fin n) (Fin n) ℂ)) :
    AnalyticOrbit (unitData (Matrix (Fin n) (Fin n) ℂ)) h O ↔ AnalyticOrbit (unitData (Matrix
      (Fin n) (Fin n) ℂ)) (matrixPrincipal n) O := by
  have he := unit_principal_value (matrix_unique_principal n) (matrix_principal_witness n) t hm
  unfold AnalyticOrbit AnalyticallyEven AnalyticallyIntegral
  simp only [he]

theorem matrix_integral_sign_test {n : ℕ} {h e f : Matrix (Fin n) (Fin n) ℂ} (t : Triple h e f)
    (hm : MinimalCentralizer e) (a : Matrix (Fin n) (Fin n) ℂ) :
    AnalyticallyIntegral (unitData (Matrix (Fin n) (Fin n) ℂ)) h a ↔ SemisimpleElement a ∧
      (unitData (Matrix (Fin n) (Fin n) ℂ)).exp ((2 * π * Complex.I : ℂ) • a) = (-1 : (Matrix
      (Fin n) (Fin n) ℂ)ˣ) ^ (n+1) := by
  have he := unit_principal_value (matrix_unique_principal n)
    (matrix_principal_witness n) t hm
  unfold AnalyticallyIntegral
  rw [he, matrix_principal_unit]

theorem matrix_even_sign_test {n : ℕ} {h e f : Matrix (Fin n) (Fin n) ℂ} (t : Triple h e f) (hm :
    MinimalCentralizer e) {x y v : Matrix (Fin n) (Fin n) ℂ} (s : Triple x y v) :
    AnalyticallyEven (unitData (Matrix (Fin n) (Fin n) ℂ)) h x ↔ neutralExp (unitData (Matrix
      (Fin n) (Fin n) ℂ)) x = (-1 : (Matrix (Fin n) (Fin n) ℂ)ˣ) ^ (n+1) := by
  have he := unit_principal_value (matrix_unique_principal n) (matrix_principal_witness n) t hm
  rw [analytic_equation _ _ (show SemisimpleElement x from neutral_span s), he,
    matrix_principal_unit]

theorem matrix_reference_defects {n : ℕ} {h e f : Matrix (Fin n) (Fin n) ℂ} (t : Triple h e f) (hm
    : MinimalCentralizer e) (a : Matrix (Fin n) (Fin n) ℂ) :
    neutralDefect (unitData (Matrix (Fin n) (Fin n) ℂ)) h a = neutralDefect (unitData (Matrix
      (Fin n) (Fin n) ℂ)) (matrixPrincipal n) a ∧ periodDefect (unitData (Matrix (Fin n) (Fin n)
      ℂ)) h a = periodDefect (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n) a := by
  have he := unit_principal_value (matrix_unique_principal n) (matrix_principal_witness n) t hm
  unfold neutralDefect periodDefect
  rw [he]
  exact ⟨rfl, rfl⟩

end BMSZ.Counting.Analytic
