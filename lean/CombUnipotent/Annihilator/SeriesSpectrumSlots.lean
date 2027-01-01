import CombUnipotent.Annihilator.SeriesSpectrumData
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Positions in a list of signed blocks

Separate the length, the copy of this length and the position within
that copy. A matching of axes to positions retains ties and zero entries.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open scoped Classical

variable {n : ℕ}

/-- Positions in blocks with the given multiplicities, indexed by length minus one. -/
abbrev signedSlots (m : Fin n → ℕ) :=
  Σ k : Fin n, Fin (m k) × Fin (k.val + 1)

/-- Read the doubled absolute exponent at one position. -/
def signedEntry (m : Fin n → ℕ) (z : signedSlots m) : ℕ :=
  stringEntry z.1.val z.2.2.val

end BMSZ.Counting.Continuation.AV.Packet
