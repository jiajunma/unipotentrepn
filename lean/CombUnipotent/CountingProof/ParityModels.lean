import CombUnipotent.CountingProof.ParityTriple
import CombUnipotent.CountingProof.ParityLabels

/-! # The two dual factors with their restricted triples
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

variable {r m n : ℕ} {f g : Family} {V : Type*}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {D : Model r f V}

variable (A : Triple D)

/-- Ranks in (6.12), measured in the given standard representation. -/
def BlockRanks (m n : ℕ) : Prop :=
  finrank ℂ (badBlock A) = dimension m (badFamily r f) ∧
  finrank ℂ (goodBlock A) = dimension n (goodFamily r f) ∧
  (f = .AH → m % 2 = 0 ∧ n % 2 = 0)

variable (h : BlockRanks A m n)

include h

/-- The bad factor in (6.15). -/
def badModel : Model m (badFamily r f) (badBlock A) :=
  parityModel A (1-goodBit r f) (bad_label r f).1 h.1
    (fun e ↦ (h.2.2 ((bad_label r f).2.2.2.mp e)).1) (by omega)

/-- The good factor in (6.14). -/
def goodModel : Model n (goodFamily r f) (goodBlock A) :=
  parityModel A (goodBit r f) (good_label r f).1 h.2.1
    (fun e ↦ (h.2.2 ((good_label r f).2.2.2.mp e)).2) (bit_lt r f)

def badTriple : Triple (badModel A h) :=
  blockTriple A _ (parity_stable (operators A) (1-goodBit r f)) rfl

def goodTriple : Triple (goodModel A h) :=
  blockTriple A _ (parity_stable (operators A) (goodBit r f)) rfl

end BMSZ.Counting.DualGroup
