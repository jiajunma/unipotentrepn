import CombUnipotent.Theory.JAMSSlotLie
import CombUnipotent.Theory.JAMSAdjointImage

/-! # Bilinear transpose and skew difference in the ordered matrix coordinates -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Transpose with respect to the bilinear form, in antidiagonal coordinates. -/
def formTranspose (f : Family) {n : ℕ} (A : Mat n) : Mat n :=
  Matrix.of fun i j ↦ gramSign f i * gramSign f j * A j.rev i.rev

/-- The unnormalized skew projection. On skew elements it is twice the identity. -/
def skewDifference (f : Family) {n : ℕ} (A : Mat n) : Mat n :=
  A - formTranspose f A

end BMSZ.Theory.Paper.JAMS.Family
