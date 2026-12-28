import CombUnipotent.Theory.SiegelCongruenceDetection
import CombUnipotent.Theory.GoodIntegralOscillatorPfCommutator

/-! # The stable subspace of symmetric polynomials -/

noncomputable section

namespace BMSZ.Theory.SiegelCongruence
open MvPolynomial
open scoped Classical ComplexConjugate
open GoodIntegral.OscillatorChoice.Rallis
open Fischer
open Fischer.Skew (basic opposite_basic opposite_plus field_basic field_plus
  row field_row opposite_row Entries Joint score score_single score_add
  Lead lead cut exclusion detected advance degree degree_eq scalar combine)
open SiegelSymmetric
open SiegelJacobi (entry entry_diag entry_swap minor minor_eq minors)
open Skew.Compact (column Adjacent liftWeight under recover strip shift_exists)

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

def space (n : ℕ) : Submodule ℂ (Poly (Slot (Fin n))) where
  carrier := {p | Symmetric p}
  zero_mem' := fun _ _ ↦ by simp
  add_mem' := by
    intro p q hp hq i j
    change Symmetric p at hp
    change Symmetric q at hq
    rw [map_add,map_add,hp i j,hq i j]
  smul_mem' := by
    intro c p hp i j
    change Symmetric p at hp
    rw [scalar,scalar,hp i j]

theorem at_entry (r t : Fin n) : entry r t ∈ space n := by
  exact SiegelJacobi.entry_sym r t

theorem sym_mul {p q : Poly (Slot (Fin n))} (hp : p ∈ space n) (hq : q ∈ space n) :
    p*q ∈ space n := by
  change Symmetric p at hp
  change Symmetric q at hq
  intro i j
  rw [pderiv_mul,pderiv_mul,hp i j,hq i j]

theorem stable (n : ℕ) : Proj.Stable (space n) := by
  intro r t p hp i j
  change Symmetric p at hp
  rw [Skew.Pf.variation_field,Skew.Pf.variation_field,hp i j,hp i t,hp t j]
  exact congrArg (_ + ·) (add_comm _ _)

end BMSZ.Theory.SiegelCongruence
