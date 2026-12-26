import CombUnipotent.Specht.SourceTransport
import CombUnipotent.Specht.WeightedPaths

/-! # Two successive symbols of a painted bipartition -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open Source Pieri
variable {col : Bool} {P Q : YoungDiagram}

/-- The two symbols are absent, both on one side, or on opposite sides.
An ordinary symmetric-group factor gives one on either side. -/
inductive Layout
  | absent
  | same (right : Bool)
  | across (rightFirst : Bool)
  deriving DecidableEq

namespace Layout

def Size : Layout → Type
  | .absent => Unit
  | .same _ => ℕ × ℕ
  | .across _ => ℕ

def allows : Layout → Bool → Bool → Bool
  | .absent, _, _ => false
  | .same r, side, _ => r == side
  | .across r, side, second => if second then r != side else r == side

def attach (S : Source) (col : Bool) : (m : Layout) → m.Size → Source
  | .absent, _ => S
  | .same r, k => (S.append col r k.1).append col r k.2
  | .across _, k => S.ordinaryBlock col k

def amount : (m : Layout) → m.Size → ℕ
  | .absent, _ => 0
  | .same _, k => k.1 + k.2
  | .across _, k => k

theorem rank_attach (S : Source) (col : Bool) (m : Layout) (k : m.Size) :
    (m.attach S col k).rank = S.rank + m.amount k := by
  cases m <;> simp [attach,amount,Nat.add_assoc]
  exact S.rank_ordinary col k

end Layout

theorem fits_refl (col : Bool) (P : YoungDiagram) : fits col P P := by
  cases col
  · exact horizontal_self P
  · exact fun _ ↦ ⟨le_rfl,by omega⟩

theorem fits_le (h : fits col P Q) : P.card ≤ Q.card := by
  cases col
  · exact card_mono h
  · exact Pieri.card_le (fun i ↦ (vertical_iff.mp h i).2)

theorem prior_spec {z : ℕ} :
    P ∈ prior col z Q ↔ fits col P Q ∧ Q.card - P.card = z := by
  rw [mem_prior]
  constructor
  · rintro ⟨h,hf⟩
    exact ⟨hf,by omega⟩
  · rintro ⟨hf,h⟩
    have := fits_le hf
    exact ⟨by omega,hf⟩

/-- Work on one side at a time. An unavailable symbol forces an identity step. -/
@[ext] structure Passage (col first second : Bool) (P : YoungDiagram) where
  start : YoungDiagram
  mid : YoungDiagram
  one : fits col start mid
  two : fits col mid P
  skipOne : first ≠ true → mid = start
  skipTwo : second ≠ true → P = mid

def stationary (col first second : Bool) (P : YoungDiagram) : Passage col first second P :=
  ⟨P,P,fits_refl _ _,fits_refl _ _,fun _ ↦ rfl,fun _ ↦ rfl⟩

@[ext] structure Stage (col : Bool) (m : Layout) (P Q : YoungDiagram) where
  left : Passage col (m.allows false false) (m.allows false true) P
  right : Passage col (m.allows true false) (m.allows true true) Q

namespace Stage

variable {m : Layout} (T : Stage col m P Q)

def first := (T.left.mid.card - T.left.start.card) + (T.right.mid.card - T.right.start.card)
def second := (P.card - T.left.mid.card) + (Q.card - T.right.mid.card)

def size : {m : Layout} → Stage col m P Q → m.Size
  | .absent, _ => ()
  | .same _, t => (t.first,t.second)
  | .across _, t => (P.card - t.left.start.card) + (Q.card - t.right.start.card)

theorem total :
    T.left.start.card + T.right.start.card + T.first + T.second = P.card + Q.card := by
  have := fits_le T.left.one
  have := fits_le T.left.two
  have := fits_le T.right.one
  have := fits_le T.right.two
  unfold first second
  omega

theorem profile : m.amount T.size = T.first + T.second := by
  have ht := T.total
  cases m with
  | absent =>
    have h₁ := T.left.skipOne (by decide)
    have h₂ := T.left.skipTwo (by decide)
    have h₃ := T.right.skipOne (by decide)
    have h₄ := T.right.skipTwo (by decide)
    have := congrArg YoungDiagram.card (h₂.trans h₁)
    have := congrArg YoungDiagram.card (h₄.trans h₃)
    change 0 = _
    omega
  | same _ => rfl
  | across _ =>
    have := fits_le T.left.one
    have := fits_le T.left.two
    have := fits_le T.right.one
    have := fits_le T.right.two
    change (P.card - T.left.start.card) + (Q.card - T.right.start.card) = _
    omega

end Stage

abbrev Slice (col : Bool) (m : Layout) (k : m.Size) (P Q : YoungDiagram) :=
  {t : Stage col m P Q // t.size = k}

end BMSZ.Counting.Wreath
