import CombUnipotent.MYD.TailColumn

/-! # The corrected orthogonal tail at a fixed pair of exponents

The flag records whether the inner last letter forces an outer s or c.
The final Boolean in the count is the independent determinant choice.
-/

noncomputable section

namespace BMSZ.AC.PacketDescent
open DualPart SignatureCounts
open scoped Classical

/-- The three disjoint tail classes allowed by the ordinary or restricted image. -/
def classes (r : Bool) (u : Exponent) : Finset TailClass :=
  ({.DD, .RC, .SS} : Finset TailClass).filter fun c =>
    Range c u ∧ (r = true → HasSC c u)

/-- Actual D-columns in the corresponding fibre, using the letter condition of (11.8). -/
abbrev Tails (m : ℕ) (r : Bool) (u : Exponent) :=
  {t : ColumnD m // t.val.tailExp = u ∧
    (r = true → .s ∈ t.val.paperTailSymbols ∨ .c ∈ t.val.paperTailSymbols)}

/-- Number of available choices for one sign with corrected integer excess. -/
def choices (a : ℤ) : ℕ :=
  if a < 0 then 0 else if a = 0 then 1 else 2

/-- A negative exponent cannot be a column weight. The restricted condition
removes the second axis at zero even before the determinant choice. -/
def capacity (m : ℕ) (r : Bool) (a b : ℤ) : ℕ :=
  if a < 0 ∨ b < 0 then 0 else Nat.card (Tails m r (a.toNat, b.toNat) × Bool)

end BMSZ.AC.PacketDescent
