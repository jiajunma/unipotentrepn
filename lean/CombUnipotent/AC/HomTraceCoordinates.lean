import CombUnipotent.AC.HomPoints

/-! # Coordinate tests for the larger moment map -/

namespace BMSZ.AC.TypeA.HomSymbol
open BMSZ
open BMSZ.AC.TypeA BMSZ.AC.TypeA.HomSymbol
open BMSZ.Howe.JointTest
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.Fock
open MvPolynomial Module
open scoped Classical
set_option maxHeartbeats 650000

/-- Trace against a matrix unit reads the transposed entry. -/
theorem trace_unit_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
  readEntry i j (Matrix.toLin' A) = A j i := by
  change Matrix.toLin' A (Pi.single i (1 : ℂ)) j = A j i
  rw [Matrix.toLin'_apply]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]

/-- The large moment composition gives the product AB. -/
theorem target_moment {N n : ℕ} (s : Fin N → Bool) (t : Fin n → Bool) (z : Sites N n → ℂ) (i j : Fin N) :
  readEntry i j ((toLarge s t z).comp (toSmall s t z)) =
        (pointA s t z * pointB s t z) j i := by
  change readEntry i j ((Matrix.toLin' (pointA s t z)).comp (Matrix.toLin' (pointB s t z))) = _
  rw [← Matrix.toLin'_mul]
  change (Matrix.toLin' (pointA s t z * pointB s t z) (Pi.single i (1 : ℂ))) j = _
  rw [Matrix.toLin'_apply]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Vanishing of all trace coordinates detects the zero map. -/
theorem entry_ext {n : ℕ} (F : Module.End ℂ (AxisSpace n))
    (h : ∀ i j : Fin n, readEntry i j F = 0) :
  F = 0 := by
  classical
  apply LinearMap.ext
  intro x
  change F x = 0
  have hcol : ∀ i : Fin n, F (Pi.single i (1 : ℂ)) = 0 := by
    intro i
    funext j
    have hj := h i j
    change F (Pi.single i (1 : ℂ)) j = 0 at hj
    exact hj
  have hx : x = Finset.univ.sum (fun i : Fin n => x i • Pi.single i (1 : ℂ)) := by
    funext k
    simp [Pi.single_apply]
  rw [hx]
  simp [hcol]

end BMSZ.AC.TypeA.HomSymbol
