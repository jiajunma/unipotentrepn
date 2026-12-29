import CombUnipotent.CountingProof.CartanVeryEven
import CombUnipotent.CountingProof.TripleChange

/-! # A second very even triple in a fixed orientation
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {D : Model n f V} {e : V ≃ₗ[ℂ] V}

theorem exchange_diagonal (h : Coordinates D D e) (X : lie D) (a : Basis (Paired n 0) ℂ V) (x : Fin n → ℤ) (k : Fin n) (he : ∀ i, e (a i) = a (flipPair k i)) (hx : ∀ i, X.val (a i) = (pairedWeight x i : ℂ) • a i) :
  ∀ i, (changeLie h X).val (a i) = (pairedWeight (flipWeight k x) i : ℂ) • a i := by
  intro i
  have hinv : flipPair k (flipPair k i) = i := by
    unfold flipPair
    exact Equiv.swap_apply_self _ _ _
  have hE : e (a (flipPair k i)) = a i := by
    rw [he (flipPair k i), hinv]
  have hchange := changeLie_apply h X (a (flipPair k i))
  rw [hE] at hchange
  rw [hchange, hx (flipPair k i), map_smul, hE, flip_pair_weight]

end BMSZ.Counting.DualGroup
