import CombUnipotent.Symmetric.Coherent

/-! # The multiplicity in Proposition 7.4 for both general linear groups -/

noncomputable section

namespace BMSZ.Counting.Symmetric
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {a b n m z : ℕ} {P Q R : YoungDiagram}
open Wreath.Source CrossAction
open BMSZ.Counting.Cartans (OrbitTable)
open BMSZ.TypeA BMSZ.Orbit
variable {xs : DualPart} {p : ℕ} {cv : Bool} {pq : Signs}

abbrev primary (hs : xs.SortedGE) (p : ℕ) :=
  diagram (parityRows xs p) (parityRows_sorted hs p)

abbrev secondary (hs : xs.SortedGE) (p : ℕ) :=
  diagram (other xs p) (other_sorted hs p)

abbrev acting (P Q : YoungDiagram) := S P.card × S Q.card

abbrev space (hs : xs.SortedGE) (p : ℕ) :=
  FDRep ℂ (acting (secondary hs p) (primary hs p))

def tau (P Q : YoungDiagram) := outer (young (part P)) (young (part Q))

def coefficient (P Q : YoungDiagram) (ρ : FDRep ℂ (acting P Q)) :=
  finrank ℂ ((tau P Q).IntertwiningMap (realize ρ))

abbrev coeff (hs : xs.SortedGE) (p : ℕ) (ρ : space hs p) :=
  coefficient (secondary hs p) (primary hs p) ρ

theorem product_eq {ρ : FDRep ℂ (acting P Q)} {L : Cartans P.card} {R : Cartans Q.card}
    (D : Comparison ρ L R) :
    coefficient P Q ρ = L.mult (part P) * R.mult (part Q) :=
  D.multiplicity _ _

abbrev RealInput (hs : xs.SortedGE) (p : ℕ) (ρ : space hs p) :=
  Comparison ρ (Cartans.real (secondary hs p).card) (Cartans.real (primary hs p).card)

abbrev QuaternionicInput (hs : xs.SortedGE) (p : ℕ) (ρ : space hs p) :=
  Comparison ρ (Cartans.even (secondary hs p).card true)
    (Cartans.even (primary hs p).card true)

theorem prop_7_4_real (hs : xs.SortedGE) {ρ : space hs p} (D : RealInput hs p ρ) :
    coeff hs p ρ = Nat.card (AR (diagram xs hs)) := by
  rw [coeff,product_eq D,Cartans.at_real,Cartans.at_real,mul_comm]
  exact Matching.real_product hs p

theorem prop_7_4_quaternionic (hs : xs.SortedGE) {ρ : space hs p}
    (D : QuaternionicInput hs p ρ) :
    coeff hs p ρ = Nat.card (AH (diagram xs hs)) := by
  rw [coeff,product_eq D,Cartans.at_even,Cartans.at_even,mul_comm]
  exact Matching.quaternionic_product hs p

end BMSZ.Counting.Symmetric
