import CombUnipotent.AC.HomImageProjector
import CombUnipotent.AC.HomProjectionMetric
import CombUnipotent.AC.HomPhaseRotation
import CombUnipotent.AC.HomUnitaryLift
import CombUnipotent.AC.HomPointBlocks
import CombUnipotent.AC.HomBasisAdjoint
import CombUnipotent.AC.HomBlockEvaluation

/-! # The Hermitian projector and its two scalar actions on a null pair -/

namespace BMSZ.AC.TypeA.HomNull
open BMSZ BMSZ.AC.TypeA BMSZ.AC.TypeA.HomSymbol BMSZ.AC.TypeA.HomCompact
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.Theory.Paper.JAMS.PolarPath
open Matrix Module
open scoped Classical ComplexConjugate
set_option maxHeartbeats 850000
open BMSZ.AC.TypeA.HomNull

/-- Project onto the graded image of B in the kernel of A. -/
theorem signed_projection {N n : ℕ} (s : Fin N → Bool) (t : Fin n → Bool) (z : Sites N n → ℂ) (hz : pointA s t z * pointB s t z = 0) :
  ∃ P : Matrix (Fin n) (Fin n) ℂ, Pᴴ = P ∧ P * P = P ∧ Respects t P ∧
        P * pointB s t z = pointB s t z ∧ pointA s t z * P = 0 := by
  obtain ⟨P, ha, hp, hk⟩ := image_projector (pointB s t z)
  have hd : (Matrix.diagonal (fun a : Fin n ↦ if t a then (1 : ℂ) else 0))ᴴ =
      Matrix.diagonal (fun a : Fin n ↦ if t a then (1 : ℂ) else 0) := by
    ext i j
    by_cases hij : i = j
    · subst j
      cases hti : t i <;> simp [Matrix.diagonal_apply, hti]
    · have hji : j ≠ i := fun h' ↦ hij h'.symm
      simp [Matrix.diagonal_apply, hij, hji]
  refine ⟨P, ha, range_idempotent hp hk, ?_, hp, ?_⟩
  · exact commutes_blocks t (range_commutes hp hk ha hd (point_intertwines s t z))
  · exact hk _ _ hz

/-- Rotate the image and its orthogonal complement by opposite phases. -/
theorem unitary_rotation {N n : ℕ} (s : Fin N → Bool) (t : Fin n → Bool) (z : Sites N n → ℂ)
    {P : Matrix (Fin n) (Fin n) ℂ} (ha : Pᴴ = P) (hp : P * P = P)
    (ht : Respects t P) (hb : P * pointB s t z = pointB s t z)
    (hk : pointA s t z * P = 0) (c : ℂ) (hc : conj c * c = 1) :
  ∃ M : Matrix (Fin n) (Fin n) ℂ, Respects t M ∧ Mᴴ * M = 1 ∧
        pointA s t z * M = c • pointA s t z ∧ Mᴴ * pointB s t z = c • pointB s t z := by
  refine ⟨conj c • P + c • (1 - P), rotation_blocks P c ht, ?_, ?_, ?_⟩
  · rw [rotation_star P c ha]
    exact rotation_cancel P c hp hc
  · exact rotation_kernel P c (pointA s t z) hk
  · rw [rotation_star P c ha]
    exact rotation_image P c (pointB s t z) hb

end BMSZ.AC.TypeA.HomNull
