import CombUnipotent.Specht.SubsetRestriction

/-! # The dimension inequality for induction with a row -/

noncomputable section

namespace BMSZ.Counting.Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

open Equiv Representation
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (i : Fin a ↪ Fin n) (σ : Representation ℂ (Perm (Fin a)) V)
  (ρ : Representation ℂ (Perm (Fin n)) W)

def rowMult (Q : YoungDiagram) : ℕ := mult (V := ↥(covariant i σ)) (n := n) (addRow i σ) Q

theorem rowMult_eq (t : Tableau n Q) :
    rowMult i σ Q = Module.finrank ℂ (rowSpace i σ (spechtRep t)) := by
  unfold rowMult
  rw [mult_eq _ t]
  exact (rowReciprocity i σ (spechtRep t)).finrank_eq.symm

variable [FiniteDimensional ℂ V]

theorem rowLower (h : ∀ Q ∈ level n, Horizontal P Q → 0 < rowMult i σ Q) :
    (∑ Q ∈ up P n, degree Q) ≤ n.choose a * Module.finrank ℂ V :=
  (lower_dim (A := Horizontal P) (ρ := addRow i σ) h).trans (dim_subset i σ)

theorem rowSharp (h : ∀ Q ∈ level n, Horizontal P Q → 0 < rowMult i σ Q)
    (he : (∑ Q ∈ up P n, degree Q) = n.choose a * Module.finrank ℂ V)
    (hq : Q.card = n) : rowMult i σ Q = if Horizontal P Q then 1 else 0 :=
  sharp_mult (A := Horizontal P) (ρ := addRow i σ) h ((dim_subset i σ).trans_eq he.symm) hq

end BMSZ.Counting.Pieri
