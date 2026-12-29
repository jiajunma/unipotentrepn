import CombUnipotent.Theory.JAMSReflectedIntervals
import CombUnipotent.Theory.JAMSUpperEntries

/-! # Reflected matrix units and test diagonals in the original column order -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-- A matrix unit together with the term required by the bilinear form.
The two entries coincide on the antidiagonal. -/
def slotVector (f : Family) {n : ℕ} (i j : Fin n) : Mat n :=
  Matrix.of fun a b ↦
    (if a = i ∧ b = j then 1 else 0) -
      gramSign f a * gramSign f b * (if b.rev = i ∧ a.rev = j then 1 else 0)

/-- A diagonal coordinate which takes opposite values at a reflected pair. -/
def slotProbe {n : ℕ} (i a : Fin n) : ℂ :=
  (if a = i then 1 else 0) - (if a = i.rev then 1 else 0)

end BMSZ.Theory.Paper.JAMS.Family
