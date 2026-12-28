import CombUnipotent.Theory.SiegelProperRows

/-! # Single-column modules of a compact orthogonal or symplectic group -/

noncomputable section

namespace BMSZ.Theory.SiegelColumns
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator
open SiegelGraph
open SiegelBlock
open SiegelLength
open SiegelWitt
open SiegelRotation
open GoodIntegral.Directional Filter Topology
open scoped ContDiff
open SiegelMinor
open SiegelTranslate
open SiegelHighest SiegelJet
open scoped Matrix Matrix.Norms.Operator
open SiegelRegular
open SiegelProper

variable {m n r N : ℕ} {b : Bool} {Q : Form (Fin m) b} {x : Fin n → ℕ}
  {i j : Fin m} {X Y Z : Mat m}

abbrev Rows (m : ℕ) := ℕ → ℕ → Fin m
abbrev Dominant (n : ℕ) := {x : Fin n → ℕ // Antitone x}

def extend (Y : H Q) : Matrix (Fin m) ℕ ℂ :=
  Matrix.of fun i j ↦ if hj : j < m then Y.val i ⟨j,hj⟩ else 0

def coefficient (Q : Form (Fin m) b) (x : Fin n → ℕ) (N : ℕ) (r : Rows m) (Y : H Q) : ℂ :=
  SiegelMinor.word (extend Y) r x N

def space (Q : Form (Fin m) b) (x : Dominant n) : Submodule ℂ (H Q → ℂ) :=
  Submodule.span ℂ (Set.range (coefficient Q x.val (∑ i, x.val i)))

/-- A one-sided compact highest-weight theorem. The only representation
spaces in this statement are functions on a single defining group. -/
def Classification (Q : Form (Fin m) b) (n : ℕ) : Prop :=
  ListOf (space (n := n) Q)

theorem tail (hb : ∀ i, x i ≤ N) (h : N ≤ r) (T : Rows m) (Y : H Q) :
    coefficient Q x N T Y = coefficient Q x r T Y := by
  apply Finset.prod_subset (Finset.range_mono h)
  intro j _ hj
  have ht : height x j = 0 := by
    unfold height
    apply Finset.card_eq_zero.mpr
    exact Finset.filter_eq_empty_iff.mpr fun i _ hi ↦ hj (Finset.mem_range.mpr (hi.trans_le (hb i)))
  rw [ht,minor,Matrix.det_isEmpty]

theorem span (Q : Form (Fin m) b) (x : Dominant n) (hb : ∀ i, x.val i ≤ N) :
    space Q x = Submodule.span ℂ (Set.range (coefficient Q x.val N)) := by
  have hu (i) : x.val i ≤ ∑ r, x.val r :=
    Finset.single_le_sum (f := x.val) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have he : coefficient Q x.val (∑ i, x.val i) = coefficient Q x.val N := by
    ext T Y
    exact (tail hu (le_max_left _ N) T Y).trans (tail hb (le_max_right _ N) T Y).symm
  rw [space,he]

end BMSZ.Theory.SiegelColumns
