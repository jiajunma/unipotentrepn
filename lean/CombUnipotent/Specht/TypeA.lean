import CombUnipotent.Specht.UnitaryTerms
import CombUnipotent.CountingProof.ABranching

/-! # The multiplicity expansions in Proposition 7.4, (7.11) and Theorem 2.15 -/

noncomputable section

namespace BMSZ.Counting.Matching
open Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

open TypeA Orbit

variable {xs : DualPart}

theorem real_product (hs : xs.SortedGE) (p : ℕ) :
    Nat.card (RealTerms (diagram (parityRows xs p) (parityRows_sorted hs p))) *
      Nat.card (RealTerms (diagram (other xs p) (other_sorted hs p))) =
        Nat.card (AR (diagram xs hs)) := by
  rw [Nat.card_congr (realTermsEquiv _),Nat.card_congr (realTermsEquiv _),prop_7_4_real hs p]

theorem quaternionic_product (hs : xs.SortedGE) (p : ℕ) :
    coreDim true (diagram (parityRows xs p) (parityRows_sorted hs p)) *
      coreDim true (diagram (other xs p) (other_sorted hs p)) =
        Nat.card (AH (diagram xs hs)) := by
  rw [core_quaternionic,core_quaternionic,prop_7_4_quaternionic hs p]

theorem unitary_good_count (P : YoungDiagram) (pq : Signs) :
    Nat.card (UnitaryAt P pq) = Nat.card (UnitFixed P pq) ∧
    Nat.card (UnitaryAt P pq) = Nat.card (SignFixed P pq) :=
  ⟨Nat.card_congr (unitaryAtEquiv P pq),Nat.card_congr
    ((unitaryAtEquiv P pq).trans (unitaryFixedEquiv P pq))⟩

theorem bad_count (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (p : ℕ) :
    coreDim false (diagram (other xs p) (other_sorted hs p)) =
      if TypeA.Paired xs p then 1 else 0 := by
  rw [core_transpose,core_quaternionic,spherical_bad hs hp]

/-- The product from Proposition 7.3, retaining the two ranks and both
signature coordinates. There are no paintings in this expression. -/
def unitaryProduct (cv : Bool) (xs : DualPart) (hs : xs.SortedGE) (pq : Signs) : ℕ :=
  let p := required cv xs
  let m := (other xs p).sum/2
  let g := diagram (parityRows xs p) (parityRows_sorted hs p)
  let d := diagram (other xs p) (other_sorted hs p)
  if m ≤ pq.1 ∧ m ≤ pq.2 then coreDim false d * Nat.card (UnitaryAt g (residual pq m))
  else 0

theorem unitary_product_eq (hs : xs.SortedGE) (cv : Bool) (pq : Signs) :
    unitaryProduct cv xs hs pq = TypeA.branching cv xs hs pq := by
  dsimp only [unitaryProduct,TypeA.branching]
  rw [core_transpose,core_quaternionic,Nat.card_congr (unitaryAtEquiv _ _)]

/-- The executable enumeration for either cover computes the Hom expansion,
including the zero cases for incompatible parity or signature. -/
theorem unitary_product (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (cv : Bool) (pq : Signs) :
    unitaryProduct cv xs hs pq = (unitaryList cv xs pq).length :=
  (unitary_product_eq hs cv pq).trans (branching_eq hs hp cv pq)

end BMSZ.Counting.Matching
