import CombUnipotent.AC.HomImageProjector
import CombUnipotent.AC.HomProjectionMetric
import CombUnipotent.AC.HomPhaseRotation
import CombUnipotent.AC.HomUnitaryLift
import CombUnipotent.AC.HomPointBlocks
import CombUnipotent.AC.HomBasisAdjoint
import CombUnipotent.AC.HomBlockEvaluation

/-! # A compact realization and its scalar effect on the point coordinates -/

namespace BMSZ.AC.TypeA.HomNull
open BMSZ BMSZ.AC.TypeA BMSZ.AC.TypeA.HomSymbol BMSZ.AC.TypeA.HomCompact
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.Theory.Paper.JAMS.PolarPath
open Matrix Module
open scoped Classical ComplexConjugate
set_option maxHeartbeats 850000
open BMSZ.AC.TypeA.HomNull

/-- The lifted compact element acts by the given block unitary and its inverse by the adjoint. -/
theorem realize_unitary {g : GroupLabel} {n : ℕ} (e : Fin n ≃ Axis g) {M : Matrix (Fin n) (Fin n) ℂ}
    (hb : Respects (positive g ∘ e) M) (hu : Mᴴ * M = 1) :
  ∃ k : compactPart g, direct _ (HomCompact.compactMatrix e k) = M ∧
        direct _ (HomCompact.compactMatrix e k⁻¹) = Mᴴ := by
  obtain ⟨hb', hu'⟩ := reindex_lift e M hb hu
  obtain ⟨k, hk⟩ := compact_lift _ (block_metric hb' hu') hu'
  refine ⟨k, unindex_compact e k hk, ?_⟩
  rw [inverse_compact e k, unindex_compact e k hk]

/-- The inverse on equal signs and the direct action on unequal signs give a common scalar. -/
theorem scalar_coordinates {N n : ℕ} (s : Fin N → Bool) (t : Fin n → Bool) (z : Sites N n → ℂ) (h : blocks t) (c : ℂ)
    (ha : pointA s t z * direct t h = c • pointA s t z)
    (hb : direct t h⁻¹ * pointB s t z = c • pointB s t z)
    (i : Fin N) (a : Fin n) :
  (if sameSign s t (i,a) then ∑ b, direct t h⁻¹ a b * z (i,b)
         else ∑ b, direct t h b a * z (i,b)) = c * z (i,a) := by
  by_cases he : s i = t a
  · have hsum : (∑ b, direct t h⁻¹ a b * z (i, b)) = c * z (i, a) := by
      calc
        _ = (direct t h⁻¹ * pointB s t z) a i :=
          (equal_column s t z h⁻¹ i a he).symm
        _ = (c • pointB s t z) a i := by rw [hb]
        _ = c * z (i, a) := by
          simp [pointA, pointB, sameSign, he]
    simpa [sameSign, he] using hsum
  · have hsum : (∑ b, direct t h b a * z (i, b)) = c * z (i, a) := by
      calc
        _ = (pointA s t z * direct t h) i a :=
          (unequal_column s t z h i a he).symm
        _ = (c • pointA s t z) i a := by rw [ha]
        _ = c * z (i, a) := by
          simp [pointA, pointB, sameSign, he]
    simpa [sameSign, he] using hsum

end BMSZ.AC.TypeA.HomNull
