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

end BMSZ.Counting.Analytic
