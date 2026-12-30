import CombUnipotent.AC.HomPoints
import CombUnipotent.AC.HomCompactMatrix
import CombUnipotent.AC.HomAxes
import CombUnipotent.Theory.GoodIntegralOscillatorMotionEvaluate

/-! # The adjoint in the painting basis -/

namespace BMSZ.AC.TypeA.HomNull
open BMSZ BMSZ.AC.TypeA BMSZ.AC.TypeA.HomSymbol BMSZ.AC.TypeA.HomCompact
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.Theory.Paper.JAMS.PolarPath
open Matrix Module
open scoped Classical ComplexConjugate
set_option maxHeartbeats 850000
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open BMSZ.Analysis.SectionTen.Moment
open MvPolynomial

/-- Recover the original compact matrix after simultaneous reindexing. -/
theorem unindex_compact {g : GroupLabel} {n : ℕ} (e : Fin n ≃ Axis g) (k : compactPart g)
    {M : Matrix (Fin n) (Fin n) ℂ} (hm : projection g (includeCompact g k) = Matrix.reindex e e M) :
  direct _ (HomCompact.compactMatrix e k) = M := by
  ext i j
  change projection g (includeCompact g k) (e i) (e j) = M i j
  have h := congrFun (congrFun hm (e i)) (e j)
  simpa [Matrix.reindex] using h

/-- The inverse compact element acts on the axis by the adjoint. -/
theorem inverse_compact {g : GroupLabel} {n : ℕ} (e : Fin n ≃ Axis g) (k : compactPart g) :
  direct _ (HomCompact.compactMatrix e k⁻¹) = (direct _ (HomCompact.compactMatrix e k))ᴴ := by
  ext i j
  change projection g (includeCompact g (k⁻¹)) (e i) (e j) =
    (projection g (includeCompact g k))ᴴ (e i) (e j)
  have h := congrFun (congrFun (compact_inverse k) (e i)) (e j)
  simpa [map_inv] using h.symm

end BMSZ.AC.TypeA.HomNull
