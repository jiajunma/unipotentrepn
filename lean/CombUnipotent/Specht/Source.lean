import CombUnipotent.Specht.BlockCoefficients

/-! # Inducing data and their ordered multiplicity functions -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Paired OAI.Saxl

/-- A linear character and the map along which it is induced. -/
structure Source where
  K : Type
  G : Type
  [letters : Fintype K]
  [group : Group G]
  [finite : Finite G]
  incl : G →* SignedPerm K
  χ : G →* ℂ

attribute [instance] Source.letters Source.group Source.finite

namespace Source
variable (S : Source) {a b : ℕ} (P Q : YoungDiagram)

def rank := Fintype.card S.K

def paired (t : ℕ) : Source where
  K := Doubled (Fin t)
  G := H (Fin t)
  incl := (H _).subtype
  χ := eta

def append (col side : Bool) (z : ℕ) : Source where
  K := S.K ⊕ Fin z
  G := S.G × SignedPerm (Fin z)
  incl := join S.incl (MonoidHom.id _)
  χ := pairChar S.χ (factor col side)

def ordinaryBlock (col : Bool) (z : ℕ) : Source where
  K := S.K ⊕ Fin z
  G := S.G × Perm (Fin z)
  incl := join S.incl permute
  χ := pairChar S.χ (ordinary col)

@[simp] theorem rank_paired (t : ℕ) : (paired t).rank = t+t := by
  change Fintype.card (Doubled (Fin t)) = _
  rw [← Fintype.card_congr (half _),Fintype.card_sum,Fintype.card_fin]

@[simp] theorem rank_append (col side : Bool) (z : ℕ) :
    (S.append col side z).rank = S.rank + z := by
  change Fintype.card (S.K ⊕ Fin z) = _
  rw [Fintype.card_sum,Fintype.card_fin]
  rfl

@[simp] theorem rank_ordinary (col : Bool) (z : ℕ) :
    (S.ordinaryBlock col z).rank = S.rank + z := rank_append S col false z

def chart (h : a+b = S.rank) : Fin a ⊕ Fin b ≃ S.K :=
  Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]; exact h)

def part (P : YoungDiagram) : Nat.Partition P.card :=
  (Pieri.partition_of_card (P := P) rfl).choose

@[simp] theorem part_eq : partitionDiagram (part P) = P :=
  (Pieri.partition_of_card (P := P) rfl).choose_spec

/-- Zero in the wrong degree. This convention removes all truncation cases
from the recursion on diagrams. -/
def mult : ℕ :=
  if h : P.card + Q.card = S.rank then
    inducedMultiplicity S.incl S.χ (label (S.chart h) (part P) (part Q))
  else 0

theorem mult_eq (e : Fin a ⊕ Fin b ≃ S.K)
    (p : Nat.Partition a) (q : Nat.Partition b)
    (hp : partitionDiagram p = P) (hq : partitionDiagram q = Q) :
    S.mult P Q = inducedMultiplicity S.incl S.χ (label e p q) := by
  have ha : P.card = a := hp ▸ partitionDiagram_card p
  have hb : Q.card = b := hq ▸ partitionDiagram_card q
  subst a b
  have h : P.card + Q.card = S.rank := by
    simpa only [Fintype.card_sum,Fintype.card_fin,rank] using Fintype.card_congr e
  have he : part P = p := partitionDiagram_injective ((part_eq P).trans hp.symm)
  have hf : part Q = q := partitionDiagram_injective ((part_eq Q).trans hq.symm)
  rw [mult,dite_eq_left h,he,hf]
  exact mult_same_char _ _ _ _ (change_character _ _ (pairYoung p q))

theorem mult_label (e : Fin a ⊕ Fin b ≃ S.K) (p : Nat.Partition a) (q : Nat.Partition b) :
    S.mult (partitionDiagram p) (partitionDiagram q) =
    inducedMultiplicity S.incl S.χ (label e p q) := mult_eq _ _ _ _ _ _ rfl rfl

theorem mult_zero (h : P.card + Q.card ≠ S.rank) : S.mult P Q = 0 := by
  rw [mult,dite_eq_right h]

theorem mult_paired (t : ℕ) :
    (paired t).mult P Q = if P = Q ∧ P.card = t then 1 else 0 := by
  by_cases h : P.card + Q.card = (paired t).rank
  · rw [mult,dite_eq_left h]
    have he := eta_all ((paired t).chart h) (part P) (part Q)
    simp only [part_eq] at he
    refine he.trans ?_
    rw [rank_paired] at h
    split_ifs <;> first | rfl | grind
  · rw [mult_zero _ _ _ h,ite_eq_right]
    rw [rank_paired] at h
    grind

end Source

end BMSZ.Counting.Wreath
