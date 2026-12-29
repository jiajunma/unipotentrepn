import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.Order.Cover

/-! # The five changes of rows needed for full classical orbit closures

This interface is independent of the order instance on partitions. It is
designed for the two covering theorems of sun123zxy, revision e67911d.
We need the implication from a cover to one of the five moves. Minimality
of a proposed move is irrelevant to the degeneration argument.
-/

noncomputable section
namespace BMSZ.AC.Rows

variable {n : ℕ}

def row (p : Nat.Partition n) := (YoungDiagram.ofPartition p).rowLen

def rowSum (p : Nat.Partition n) (k : ℕ) := ∑ i ∈ Finset.range k, row p i

/-- Orthogonal spaces have odd single rows, symplectic spaces even ones. -/
def single (o : Bool) (m : ℕ) : Prop := if o then Odd m else Even m

def allowed (o : Bool) (p : Nat.Partition n) : Prop :=
  ∀ m, single (!o) m → Even (p.parts.count m)

/-- The arguments record the larger then the smaller shape. A row of length
zero is permitted. Unchanged spectator rows are retained at the same indices. -/
inductive Change (o : Bool) (x y : ℕ → ℕ) : Prop
  | equalize {i j : ℕ} (ij : i < j) (a : single o (x i)) (b : single o (x j))
      (gap : x i = x j + 2) (left : x i = y i + 1) (right : y j = x j + 1)
      (rest : ∀ k, k ≠ i → k ≠ j → y k = x k)
  | two {i j : ℕ} (ij : i < j) (a : single o (x i)) (b : single o (x j))
      (gap : x j + 4 ≤ x i) (left : x i = y i + 2) (right : y j = x j + 2)
      (rest : ∀ k, k ≠ i → k ≠ j → y k = x k)
  | split {i j : ℕ} (ij : i < j) (a : single o (x i)) (b : single (!o) (x j))
      (same : x j = x (j+1)) (gap : x j + 3 ≤ x i)
      (left : x i = y i + 2) (r₁ : y j = x j + 1) (r₂ : y (j+1) = x (j+1) + 1)
      (rest : ∀ k, k ≠ i → k ≠ j → k ≠ j+1 → y k = x k)
  | merge {i j : ℕ} (ij : i+1 < j) (a : single (!o) (x i)) (same : x i = x (i+1))
      (b : single o (x j)) (gap : x j + 3 ≤ x i)
      (l₁ : x i = y i + 1) (l₂ : x (i+1) = y (i+1) + 1) (right : y j = x j + 2)
      (rest : ∀ k, k ≠ i → k ≠ i+1 → k ≠ j → y k = x k)
  | paired {i j : ℕ} (ij : i+1 < j) (a : single (!o) (x i)) (s : x i = x (i+1))
      (b : single (!o) (x j)) (t : x j = x (j+1)) (gap : x j + 2 ≤ x i)
      (l₁ : x i = y i + 1) (l₂ : x (i+1) = y (i+1) + 1)
      (r₁ : y j = x j + 1) (r₂ : y (j+1) = x (j+1) + 1)
      (rest : ∀ k, k ≠ i → k ≠ i+1 → k ≠ j → k ≠ j+1 → y k = x k)

/-- Increasing relation. A geometric specialization runs from q to p. -/
def step (o : Bool) (p q : Nat.Partition n) : Prop :=
  allowed o p ∧ allowed o q ∧ Change o (row q) (row p)

/-- The precise combinatorial input. No orbit closure occurs in this statement. -/
def Generation (o : Bool) (n : ℕ) : Prop :=
  (o = false → Even n) →
  ∀ p q : Nat.Partition n, allowed o p → allowed o q →
    (∀ k, rowSum p k ≤ rowSum q k) → Relation.ReflTransGen (step o) p q

end BMSZ.AC.Rows
