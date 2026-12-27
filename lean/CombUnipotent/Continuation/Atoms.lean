import CombUnipotent.Continuation.Stock

/-! # Irreducibles and the oriented diagonal in one factor -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal

/-- Conjugating by an odd sign change exchanges I and II. -/
def turn (u : Bool) (a : Branch) : Branch :=
  if u then (if a = .I then .II else .I) else a

theorem turn_inj (u : Bool) : Function.Injective (turn u) := by
  intro a b
  cases a <;> cases b <;> cases u <;> decide

theorem eigen_turn (n : ℕ) (hn : n ≠ 0) (a : Branch) :
    eigen n (turn true a) = -eigen n a := by
  cases a <;> simp [eigen,turn,hn]

variable {c : Component} {p : Pair}

def doubleChart (hp : Ranked c p) (hs : Split c p) : c.I ≃ Letters p.1.card :=
  (c.S.chart (a := p.1.card) (b := p.1.card) (by rw [Ranked,← hs.2.1] at hp; exact hp)).symm.trans
    (half _)

def doubleEven (hp : Ranked c p) (hs : Split c p) :
    factorGroup c ≃* even (Letters p.1.card) :=
  (parityEquiv hs.1).trans (evenCongr (doubleChart hp hs))

/-- The flag u records the parity change from a nonnegative chart.
It acts only on a nonempty diagonal of an even factor. -/
def atom (hp : Ranked c p) (u : Bool) (a : Branch) : FDRep ℂ (factorGroup c) :=
  if hs : Split c p then
    FDRep.of ((chosen (part p.1) (turn u a)).comp (doubleEven hp hs).toMonoidHom)
  else FDRep.of (stock hp)

abbrev atomRep (hp : Ranked c p) (u : Bool) (a : Branch) := realize (atom hp u a)

theorem atom_of_neg (hp : Ranked c p) (hn : ¬Split c p) (u : Bool) (a : Branch) :
    atom hp u a = FDRep.of (stock hp) := dite_eq_right hn

theorem atom_of_pos (hp : Ranked c p) (hs : Split c p) (u : Bool) (a : Branch) :
    atom hp u a =
      FDRep.of ((chosen (part p.1) (turn u a)).comp (doubleEven hp hs).toMonoidHom) :=
  dite_eq_left hs

theorem atom_simple (hp : Ranked c p) (u : Bool) (a : Branch) : (atomRep hp u a).IsIrreducible := by
  unfold atomRep
  by_cases hs : Split c p
  · rw [atom_of_pos hp hs]
    exact simple_reindex (doubleEven hp hs) _ (chosen_simple _ _)
  · rw [atom_of_neg hp hs]
    exact stock_simple hp hs

theorem atom_ordinary (hp : Ranked c p) (hn : ¬Split c p) (u : Bool) (a : Branch) :
    (atomRep hp u a).character = (stock hp).character := by
  rw [atomRep,atom_of_neg hp hn]
  rfl

theorem atom_split (hp : Ranked c p) (hs : Split c p) (u : Bool) (a : Branch)
    (g : factorGroup c) :
    (atomRep hp u a).character g =
      (chosen (part p.1) (turn u a)).character (doubleEven hp hs g) := by
  rw [atomRep,atom_of_pos hp hs]
  rfl

theorem eigen_sum (n : ℕ) (hn : n ≠ 0) (u : Bool) (F : ℂ → ℂ) :
    F 1 + F (-1) = F (eigen n (turn u .I)) + F (eigen n (turn u .II)) := by
  rcases direction_cases (I := Fin n) true with ha|ha <;> cases u <;>
    simp [eigen,turn,hn,ha,add_comm]

theorem atom_sum (hp : Ranked c p) (hs : Split c p) (u : Bool) (g : factorGroup c) :
    (stock hp).character g =
      (atomRep hp u .I).character g + (atomRep hp u .II).character g := by
  obtain ⟨P,Q⟩ := p
  have he : P = Q := hs.2.1
  subst Q
  rw [atom_split hp hs,atom_split hp hs]
  have ht := branch_split (c.S.chart hp) (part P) (doubleChart hp hs) (parityEquiv hs.1 g)
  have hn : P.card ≠ 0 := hs.2.2
  exact ht.trans (eigen_sum P.card hn u
    (fun v ↦ (piece (youngMetric (part P)) v).character (doubleEven hp hs g)))

end BMSZ.Counting.Continuation
