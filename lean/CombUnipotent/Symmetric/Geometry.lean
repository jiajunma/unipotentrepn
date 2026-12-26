import CombUnipotent.Symmetric.Spectrum

/-! # Identify the type A orbit cutoff with the transpose of the full dual diagram -/

noncomputable section

namespace BMSZ.Counting.Symmetric
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction Wreath.Source Continuation
open BMSZ.TypeA BMSZ.Orbit
variable {n m : ℕ} {P Q : YoungDiagram}
variable {xs : DualPart} {p : ℕ} {cv : Bool} {pq : Signs}

theorem width_add (xs : DualPart) (p i : ℕ) :
    width (other xs p) i + width (parityRows xs p) i = width xs i := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x % 2 = p <;>
      simp [TypeA.other,parityRows,h] at * <;>
      omega

theorem orbit_add (hs : xs.SortedGE) (p i : ℕ) :
    (secondary hs p).rowLen i + (primary hs p).rowLen i = (diagram xs hs).rowLen i := by
  simp only [secondary,primary,row_diagram,width_add]

theorem top_add (hs : xs.SortedGE) (p k : ℕ) :
    top (secondary hs p) k + top (primary hs p) k = top (diagram xs hs) k := by
  simp only [top,← sum_add_distrib,← Nat.cast_add,orbit_add]

theorem geometric (hs : xs.SortedGE) (p : ℕ)
    (l : Index (secondary hs p).card (primary hs p).card) :
    allowed (point (secondary hs p) (primary hs p)) l ↔
    ∀ k, top (partitionDiagram l.1) k + top (partitionDiagram l.2) k ≤ top (diagram xs hs) k := by
  simp only [allowed,part_eq,Below,top_add]

end BMSZ.Counting.Symmetric
