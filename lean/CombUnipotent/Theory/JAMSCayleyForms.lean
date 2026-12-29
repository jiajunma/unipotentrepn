import CombUnipotent.Theory.JAMSSplitGeneration
import CombUnipotent.Theory.JAMSCayleyEntries
import CombUnipotent.Theory.JAMSCayleyEntriesProofs
import CombUnipotent.Theory.JAMSCayleyEntriesIdentities
import CombUnipotent.Theory.JAMSCayleyCoordinates
import CombUnipotent.Theory.JAMSCayleyCoordinatesProofs
import CombUnipotent.Theory.JAMSCayleyCoordinatesIdentities

/-! # Real and unitary coordinates for the split rank one action -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo

open Matrix

def cayleyBasis : Mat 2 := !![1, Complex.I; 1, -Complex.I]

def cayleyInverse : Mat 2 := !![1 / 2, 1 / 2; -Complex.I / 2, Complex.I / 2]

def splitMetric : Mat 2 := !![1, 0; 0, -1]

def alternating : Mat 2 := !![0, 1; -1, 0]

/-- This is conjugation of the defining matrix, including the complexification. -/
def cayley (g : RealGL 2) : Mat 2 :=
  cayleyBasis * realMatrix g * cayleyInverse

theorem cayley_mul (g h : RealGL 2) : cayley (g * h) = cayley g * cayley h := by
  have he : realMatrix (g * h) = realMatrix g * realMatrix h :=
    real_cast_product g.val h.val
  unfold cayley
  rw [he]
  exact coordinate_product cayley_left_inverse _ _

theorem cayley_recovery (g : RealGL 2) :
    cayleyInverse * cayley g * cayleyBasis = realMatrix g :=
  coordinate_recovery cayley_left_inverse _

theorem cayley_determinant (g : RealGL 2) :
    (cayley g).det = (g.val.det : ℂ) :=
  (coordinate_determinant cayley_right_inverse (realMatrix g)).trans
    (real_cast_determinant g.val)

/-- A real determinant one matrix preserves the alternating form by both
transpose and conjugate transpose. In the new basis it preserves the signed form. -/
theorem cayley_metric (g : RealGL 2) (hd : g.val.det = 1) :
    (cayley g)ᴴ * splitMetric * cayley g = splitMetric := by
  refine coordinate_isometry (X := realMatrix g)
    (show cayleyBasis * cayleyInverse = 1 from cayley_right_inverse) ?_
  have hv : (realMatrix g).det = 1 := by
    rw [show (realMatrix g).det = (g.val.det : ℂ) from real_cast_determinant _, hd,
      Complex.ofReal_one]
  have ht : (realMatrix g)ᴴ = (realMatrix g)ᵀ := real_conjugate_transpose _
  have hh : cayleyBasisᴴ * splitMetric * cayleyBasis =
      (2 * Complex.I) • alternating := cayley_pairing
  have ha : (realMatrix g)ᵀ * alternating * realMatrix g =
      (realMatrix g).det • alternating := alternating_transpose _
  rw [hh, scalar_pairing, ht, ha, hv, one_smul]

theorem real_coordinates {g : Mat 2} (hd : g.det = 1)
    (hu : gᴴ * splitMetric * g = splitMetric) :
    let y := cayleyInverse * g * cayleyBasis
    y.det = 1 ∧ Matrix.of (fun i j ↦ ((y i j).re : ℂ)) = y := by
  let y := cayleyInverse * g * cayleyBasis
  have h₁ : y.det = 1 := (coordinate_determinant cayley_left_inverse g).trans hd
  have hh : cayleyBasisᴴ * splitMetric * cayleyBasis =
      (2 * Complex.I) • alternating := cayley_pairing
  have hy : yᴴ * (cayleyBasisᴴ * splitMetric * cayleyBasis) * y =
      cayleyBasisᴴ * splitMetric * cayleyBasis :=
    coordinate_isometry_back cayley_right_inverse hu
  rw [hh, scalar_pairing] at hy
  have he : yᴴ * alternating * y = alternating := cancel_imaginary_pairing hy
  have ht : yᵀ * alternating * y = y.det • alternating := alternating_transpose _
  rw [h₁, one_smul] at ht
  exact ⟨h₁, conjugate_transpose_real (transpose_from_alternating h₁ (he.trans ht.symm))⟩

end BMSZ.Theory.Paper.JAMS.RankTwo
