import CombUnipotent.CountingProof.MixedCount

/-!
# What the finite part of Counting proves

The formula for labels has no input about a set of representations.
For a proposed cardinality n, the numerical statement of Theorem 2.27
is equivalent to the cardinality comparison of Corollary 8.7.
-/

namespace BMSZ.Counting.ClassicalLabels
open Analysis (Kind)
open DualPart Orbit

variable {xs : DualPart} {s : Kind}

/-- The two finite sets in the good parity enumeration at fixed signature.
The only hypothesis is a partition of the specified type and parity. -/
theorem fixed (hg : OrbitInput xs (root s)) (z : Signs) :
    Nat.card (FamilyAt xs s z) =
      (if s = .Cstar ∨ s = .Dstar then 1 else 2 ^ (primitivePairs xs (root s)).card)
        * Nat.card (SpecialAt xs s z) := by
  rw [card_family hg,card_special hg,goodCount,decorations]
  cases s <;> rfl

/-- Expanded specification using actual cardinalities of the two sets. -/
def fixedSpec {xs : DualPart} {s : Kind} (_ : OrbitInput xs (root s)) (z : Signs) : Prop :=
  Nat.card (FamilyAt xs s z) =
    (if s = .Cstar ∨ s = .Dstar then 1 else 2 ^ (primitivePairs xs (root s)).card)
      * Nat.card (SpecialAt xs s z)

/-- Including relevance, both very even branches, and the good part
of an orbit of arbitrary parity. -/
theorem mixed (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) :
    Nat.card (Coherent h z i) =
      if Relevant xs s z i then
        Bad.glCount (bad xs s) s * (decorations (good xs s) s *
          Nat.card (SpecialAt (good xs s) s (reduced xs s z)))
      else 0 :=
  (mixedCount_eq h z i).trans (mixed_formula h z i)

theorem reduced (h : DualOrbit xs (root s)) (hg : OrbitInput xs (root s))
    (z : Signs) (i : Branch) :
    Nat.card (Coherent h z i) = Nat.card (FamilyAt xs s z) := by
  rw [mixedCount_eq,good_only hg,card_family hg]

/-- For *any* proposed count the only remaining equality in the good
parity case is the comparison with the index set in Corollary 8.7. -/
theorem count_iff (h : DualOrbit xs (root s)) (hg : OrbitInput xs (root s))
    (z : Signs) (i : Branch) (n : ℕ) :
    n = decorations xs s * Nat.card (SpecialAt xs s z) ↔
      n = Nat.card (Coherent h z i) := by
  rw [reduced h hg,card_family hg,card_special hg,goodCount]

theorem bound_iff (h : DualOrbit xs (root s)) (hg : OrbitInput xs (root s))
    (z : Signs) (i : Branch) (n : ℕ) :
    n ≤ decorations xs s * Nat.card (SpecialAt xs s z) ↔
      n ≤ Nat.card (Coherent h z i) := by
  rw [reduced h hg,card_family hg,card_special hg,goodCount]

end BMSZ.Counting.ClassicalLabels
