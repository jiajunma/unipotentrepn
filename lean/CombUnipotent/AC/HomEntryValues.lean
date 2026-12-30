import CombUnipotent.AC.HomPoints

/-! # Evaluation of the two signed creation sums -/

namespace BMSZ.AC.TypeA.HomSymbol
open BMSZ
open BMSZ.AC.TypeA BMSZ.AC.TypeA.HomSymbol
open BMSZ.Howe.JointTest
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.Fock
open MvPolynomial Module
open scoped Classical
set_option maxHeartbeats 650000
open BMSZ.Theory.Paper.JAMS.Quadratic

/-- The target creation sum reads the transposed entry of AB. -/
theorem target_value {N n : ℕ} (s : Fin N → Bool) (t : Fin n → Bool) (z : Sites N n → ℂ) (i j : Fin N) :
  eval z (targetEntry s t i j) = (pointA s t z * pointB s t z) j i := by
  unfold targetEntry
  simp only [map_sum, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp only [quadraticSite, map_mul]
  cases hia : sameSign s t (i, a) <;>
    cases hja : sameSign s t (j, a) <;>
      simp [pointA, pointB, hia, hja, eval_X, mul_comm]

/-- The input creation sum reads the transposed entry of BA. -/
theorem source_value {N n : ℕ} (s : Fin N → Bool) (t : Fin n → Bool) (z : Sites N n → ℂ) (a c : Fin n) :
  eval z (sourceEntry s t a c) = (pointB s t z * pointA s t z) c a := by
  classical
  unfold sourceEntry
  rw [map_sum, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i hi
  cases hbc : sameSign s t (i, c) <;>
    cases hba : sameSign s t (i, a) <;>
      simp [quadraticSite, pointA, pointB, map_mul, eval_X, LinearMap.proj, hbc, hba, mul_comm]

end BMSZ.AC.TypeA.HomSymbol
