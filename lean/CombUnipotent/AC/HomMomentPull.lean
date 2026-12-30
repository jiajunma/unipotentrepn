import CombUnipotent.AC.HomSite
import CombUnipotent.AC.HomSiteDegree
import CombUnipotent.AC.HomRemainders
import CombUnipotent.AC.HomEntryValues
import CombUnipotent.AC.HomDualExpansion
import CombUnipotent.AC.HomTraceWord
import CombUnipotent.AC.HomTraceCoordinates
import CombUnipotent.AC.HomSourceMoment

/-! # The two trace entries under the moment pullbacks -/

namespace BMSZ.AC.TypeA.HomSymbol
open BMSZ
open BMSZ.AC.TypeA BMSZ.AC.TypeA.HomSymbol
open BMSZ.Howe.JointTest
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.Fock
open MvPolynomial Module
open scoped Classical
set_option maxHeartbeats 650000
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Quadratic
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The target pullback of a trace variable gives the target creation sum. -/
theorem target_pull {N n : ℕ} (s : Fin N → Bool) (t : Fin n → Bool) (i j : Fin N) :
  pullback (toSmall s t) (toLarge s t) (X (readEntry i j)) = targetEntry s t i j := by
  apply MvPolynomial.funext
  intro z
  change eval z
      (MvPolynomial.aeval (quadratic (toSmall s t) (toLarge s t))
        (X (readEntry i j))) = eval z (targetEntry s t i j)
  rw [aeval_X]
  conv_lhs =>
    rw [← aeval_eq_eval, quadratic_eval]
  simp only [target_value, target_moment]

/-- The source pullback gives the input creation sum. -/
theorem source_pull {N n : ℕ} (s : Fin N → Bool) (t : Fin n → Bool) (a c : Fin n) :
  pullback (toLarge s t) (toSmall s t) (X (readEntry a c)) = sourceEntry s t a c := by
  apply MvPolynomial.funext
  intro z
  change eval z (MvPolynomial.aeval (quadratic (toLarge s t) (toSmall s t))
      (X (readEntry a c))) = eval z (sourceEntry s t a c)
  rw [aeval_X]
  conv_lhs => rw [← aeval_eq_eval]
  rw [quadratic_eval]
  simp only [source_moment s t z a c, source_value s t z a c]

/-- Extend the identity to every functional of the smaller endomorphism algebra. -/
theorem source_linear {N n : ℕ} (s : Fin N → Bool) (t : Fin n → Bool) (u : Coordinate (AxisSpace n)) :
  quadratic (toLarge s t) (toSmall s t) u =
        ∑ i : Fin n, ∑ j : Fin n, coefficient u i j • sourceEntry s t i j := by
  apply MvPolynomial.funext
  intro z
  simp only [← aeval_eq_eval]
  rw [quadratic_eval, coordinate_expansion]
  simp only [map_sum, map_smul]
  simp only [aeval_eq_eval]
  first
    | (simp only [source_value, source_moment] <;> rfl)
    | (simp only [source_value, ← source_moment] <;> rfl)
    | (simp only [source_value, source_moment, smul_eq_mul] <;> rfl)
    | (simp only [source_value, ← source_moment, smul_eq_mul] <;> rfl)
    | (simp only [source_value] <;> rfl)
    | (simp only [← source_value, source_moment] <;> rfl)
    | (simp only [← source_value, ← source_moment] <;> rfl)
    | (simp only [← source_value] <;> rfl)

end BMSZ.AC.TypeA.HomSymbol
