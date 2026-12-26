import CombUnipotent.Symmetric.Sums

/-! # The three type A modules in Propositions 7.1, 7.2 and 7.3 -/

noncomputable section

namespace BMSZ.Counting.Symmetric
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {a b n m z : ℕ} {P Q R : YoungDiagram}

/-- A family of inducing terms for one factor. -/
structure Cartans (n : ℕ) where
  I : Type
  [enum : Fintype I]
  term : I → Inducer n

attribute [instance] Cartans.enum

namespace Cartans
variable (T : Cartans n)

def rep := directSum (fun i ↦ (T.term i).rep)

abbrev places (p : Nat.Partition n) := Σ i, Fin ((T.term i).mult p)

theorem multiplicity (p : Nat.Partition n) :
    finrank ℂ ((young p).IntertwiningMap T.rep) = Nat.card (T.places p) := by
  refine (hom_sum (fun i : T.I ↦ (T.term i).rep) (young p)).trans ?_
  simp only [places,Nat.card_sigma,Nat.card_fin,Inducer.hom]

def real (n : ℕ) : Cartans n where
  I := Profile n
  enum := Fintype.ofFinite _
  term x := x.inducer false

def unitary (n : ℕ) (pq : Orbit.Signs) : Cartans n where
  I := {x : Profile n // x.signature = pq}
  enum := Fintype.ofFinite _
  term x := x.val.inducer true

def paired (t : ℕ) (eps : Bool) : Cartans (2*t) where
  I := Unit
  term _ := Inducer.core t eps

def selectedPlaces (p : Nat.Partition n) (pq : Orbit.Signs) :
    (unitary n pq).places p ≃ {w : Slots p true // w.1.signature = pq} where
  toFun x := ⟨⟨x.1.val,x.2⟩,x.1.property⟩
  invFun x := ⟨⟨x.val.1,x.property⟩,x.val.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem real_mult (p : Nat.Partition n) :
    finrank ℂ ((young p).IntertwiningMap (real n).rep) =
      Nat.card (Matching.RealTerms (partitionDiagram p)) :=
  (multiplicity _ _).trans (Nat.card_congr (paths p false))

theorem unitary_mult (p : Nat.Partition n) (pq : Orbit.Signs) :
    finrank ℂ ((young p).IntertwiningMap (unitary n pq).rep) =
      Nat.card (Matching.UnitaryAt (partitionDiagram p) pq) :=
  (multiplicity _ _).trans (Nat.card_congr ((selectedPlaces p pq).trans (selected p pq)))

theorem paired_mult (t : ℕ) (eps : Bool) (p : Nat.Partition (2*t)) :
    finrank ℂ ((young p).IntertwiningMap (paired t eps).rep) =
      Matching.coreDim eps (partitionDiagram p) := by
  rw [multiplicity,places,Nat.card_sigma]
  change (∑ _ : Unit, Nat.card (Fin ((Inducer.core t eps).mult p))) = _
  rw [Fintype.sum_unique,Nat.card_fin,Inducer.core_mult]

end Cartans

end BMSZ.Counting.Symmetric
