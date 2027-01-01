import CombUnipotent.Annihilator.SeriesProbeRows

/-! # The absolute strings of the signed inducing blocks

Index a block of size k + 1 by k and double all exponents. Repeated
blocks and repeated absolute entries are counted with multiplicity.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open scoped Classical

variable {n : ℕ} {ι : Type}

/-- Twice the absolute value of the entry in position j of a block of size k + 1. -/
def stringEntry (k j : ℕ) : ℕ := Int.natAbs ((k : ℤ) - 2 * (j : ℤ))

/-- Multiplicity of an absolute entry in a single block. -/
def stringCount (k r : ℕ) : ℕ :=
  ((Finset.range (k + 1)).filter (fun j ↦ stringEntry k j = r)).card

/-- Multiplicities across all blocks of a given sign. -/
def signedSpectrum (m : Fin n → ℕ) (r : Fin n) : ℕ :=
  ∑ k, m k * stringCount k.val r.val

/-- Read the selected positions in the common leading exponent. -/
def axisSpectrum (a : ι → ℕ) (A : Finset ι) (r : Fin n) : ℕ :=
  (A.filter (fun i ↦ a i = r.val)).card

end BMSZ.Counting.Continuation.AV.Packet
