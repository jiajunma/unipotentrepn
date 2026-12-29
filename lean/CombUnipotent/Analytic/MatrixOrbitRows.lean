import CombUnipotent.Analytic.UnitOrbitGeometry
import CombUnipotent.Analytic.MatrixRowSpectrum
import CombUnipotent.Analytic.MatrixOrbitEquations
import CombUnipotent.Analytic.MatrixGradingChain

/-! # Parity of the intrinsic row lengths and evenness of an orbit -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting BMSZ.Orbit BMSZ.Orbit.StringSpace
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem matrix_sign_dimensions_total {ι : Type*} [Fintype ι] [DecidableEq ι] {h e f : Matrix ι ι
    ℂ} (t : Triple h e f) :
    finrank ℂ (Module.End.eigenspace (Matrix.toLin' (neutralExp (unitData (Matrix ι ι ℂ))
      h).val) 1) + finrank ℂ (Module.End.eigenspace (Matrix.toLin' (neutralExp (unitData (Matrix
      ι ι ℂ)) h).val) (-1)) = Fintype.card ι := by
  rw [matrix_sign_dimension t 1, matrix_sign_dimension t (-1)]
  rw [chain_sign_size_total ((matrix_chain_nilpotent_iff e).mpr (matrix_chain_nilpotent t))]
  simp [Module.finrank_pi]

theorem matrix_sign_intrinsic {ι : Type*} [Fintype ι] [DecidableEq ι] {h e f : Matrix ι ι ℂ} (t :
    Triple h e f) {p u v : Matrix ι ι ℂ} (s : Triple p u v) (hr : ∀ k, matrixPowerRank e k =
    matrixPowerRank u k) (z : ℂ) :
    finrank ℂ (Module.End.eigenspace (Matrix.toLin' (neutralExp (unitData (Matrix ι ι ℂ))
      h).val) z) = finrank ℂ (Module.End.eigenspace (Matrix.toLin' (neutralExp (unitData (Matrix
      ι ι ℂ)) p).val) z) := by
  rw [matrix_sign_dimension t z, matrix_sign_dimension s z]
  exact chain_sign_size_intrinsic (T := Matrix.toLin' e) (U := Matrix.toLin' u) hr z

theorem matrix_neutral_analytic_rows {n : ℕ} {h e f : Matrix (Fin n) (Fin n) ℂ} (t : Triple h e f)
    :
    AnalyticallyEven (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n) h ↔ ∀ i, 0 <
      chainCount (Matrix.toLin' e) i → (i+1) % 2 = n % 2 := by
  rw [analytic_equation _ _ (show SemisimpleElement h from neutral_span t),
    matrix_principal_unit, matrix_sign_unit t, chain_uniform_parity]

theorem matrix_orbit_even_rows {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hx : IsNilpotent X) :
    EvenOrbit (unitData (Matrix (Fin n) (Fin n) ℂ)) (adjointOrbit (unitData (Matrix (Fin n) (Fin
      n) ℂ)) X) ↔ ∀ i, 0 < chainCount (Matrix.toLin' X) i → ∀ j, 0 < chainCount (Matrix.toLin'
      X) j → (i+1) % 2 = (j+1) % 2 := by
  obtain ⟨h, f, r⟩ := matrix_nilpotent_represented hx
  rw [unit_orbit_even_spec r, matrix_sign_even r.1, chain_uniform_common]
  constructor
  · intro H i hi j hj
    have hij := (chain_parity_sign i j).mp (H i hi j hj)
    omega
  · intro H i hi j hj
    apply (chain_parity_sign i j).mpr
    have hij := H i hi j hj
    omega

theorem matrix_orbit_uniform_test {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hx : IsNilpotent X) :
    EvenOrbit (unitData (Matrix (Fin n) (Fin n) ℂ)) (adjointOrbit (unitData (Matrix (Fin n) (Fin
      n) ℂ)) X) ↔ (∀ i, 0 < chainCount (Matrix.toLin' X) i → Odd (i+1)) ∨ (∀ i, 0 < chainCount
      (Matrix.toLin' X) i → Even (i+1)) := by
  obtain ⟨h, f, r⟩ := matrix_nilpotent_represented hx
  rw [unit_orbit_even_spec r, matrix_sign_even r.1, chain_uniform_odd, chain_uniform_even]

theorem matrix_orbit_analytic_rows {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hx : IsNilpotent X) :
    AnalyticOrbit (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n) (adjointOrbit
      (unitData (Matrix (Fin n) (Fin n) ℂ)) X) ↔ ∀ i, 0 < chainCount (Matrix.toLin' X) i → (i+1)
      % 2 = n % 2 := by
  obtain ⟨h, f, r⟩ := matrix_nilpotent_represented hx
  rw [unit_orbit_neutral_spec matrix_principal_generators r,
    matrix_principal_unit, matrix_sign_unit r.1, chain_uniform_parity]

theorem matrix_orbit_analytic_rank {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hx : IsNilpotent X) :
    AnalyticOrbit (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n) (adjointOrbit
      (unitData (Matrix (Fin n) (Fin n) ℂ)) X) ↔ ∀ i, 2 * matrixPowerRank X (i+1) <
      matrixPowerRank X i + matrixPowerRank X (i+2) → (i+1) % 2 = n % 2 := by
  obtain ⟨h, f, r⟩ := matrix_nilpotent_represented hx
  rw [unit_orbit_neutral_spec matrix_principal_generators r, matrix_principal_unit,
    matrix_sign_unit r.1, chain_uniform_parity]
  simp only [matrixPowerRank, chain_count_positive]

theorem matrix_orbit_even_rank {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hx : IsNilpotent X) :
    EvenOrbit (unitData (Matrix (Fin n) (Fin n) ℂ)) (adjointOrbit (unitData (Matrix (Fin n) (Fin
      n) ℂ)) X) ↔ ∀ i, 2 * matrixPowerRank X (i+1) < matrixPowerRank X i + matrixPowerRank X
      (i+2) → ∀ j, 2 * matrixPowerRank X (j+1) < matrixPowerRank X j + matrixPowerRank X (j+2) →
      i % 2 = j % 2 := by
  obtain ⟨h, f, r⟩ := matrix_nilpotent_represented hx
  rw [unit_orbit_even_spec r, matrix_sign_even r.1, chain_uniform_common]
  simp only [matrixPowerRank, chain_count_positive, chain_parity_sign]

end BMSZ.Counting.Analytic
