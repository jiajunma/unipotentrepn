import CombUnipotent.Homogeneous.DoubleRankCount
import CombUnipotent.Homogeneous.DoubleRankFirstStatement

/-! # The signed induction coefficient and all intermediate signatures -/

noncomputable section
namespace BMSZ.Homogeneous
open BMSZ.Orbit SYD
open scoped Classical

variable {xs : DualPart} {F E Z : SYD} {b : Analysis.Kind} {a p q : Signs}

variable (h : Situation b xs E) (hn : 2 ≤ xs.sum)
  (ht : Typed b.dual Z) (hz : HasShape Z (doubledOrbit b xs (cols E).sum))
  (hq : sig Z = sig E + eqPair (kappa b xs.sum (cols E).sum))

/-- The intermediate signatures, before the two tests on a
common space in the symplectic and metaplectic cases. -/
def middleSignatures (b : Analysis.Kind) (N : ℕ) : Finset Signs :=
  if oddFree b then signatures b N else {eqPair (N / 2)}

include h hn ht hz hq in
theorem cstar_count (hc : b = .Cstar) (hu : xs.sum % 2 = 0) :
    ∑ p ∈ signatures b xs.sum, rankUnit (through b xs E p Z) =
      induced b.dual (kappa b xs.sum (cols E).sum) E (point Z) := by
  subst b
  have hv := prop_10_5_d h hu
  dsimp only at hv
  rw [show Analysis.Kind.Cstar.dual = .Dstar from rfl,← hv,sum_apply]
  apply Finset.sum_congr rfl
  intro p hp
  exact (quaternionic_coordinate h hn ht hz hq rfl (mem_signatures.mp hp).1).symm

include h hn ht hz hq in
theorem dstar_count (hc : b = .Dstar) (hu : xs.sum % 2 = 0) :
    rankUnit (through b xs E (eqPair (xs.sum / 2)) Z) =
      induced b.dual (kappa b xs.sum (cols E).sum) E (point Z) := by
  subst b
  have hv := prop_10_5_c h hu
  dsimp only at hv
  rw [show Analysis.Kind.Dstar.dual = .Cstar from rfl,← hv]
  exact (quaternionic_coordinate h hn ht hz hq rfl (by dsimp [eqPair]; omega)).symm

include h hn ht hz hq in
/-- T4, including all the excluded labels. The coefficient on the
right is the signed induction coefficient of (9.36)–(9.37).
There are two copies exactly in the orthogonal intermediate cases. -/
theorem signed_count (he : quaternionic b → xs.sum % 2 = 0) :
    (if (b = .C ∨ b = .M) ∧ (cols E).sum = xs.tail.sum then (2 : ℤ) else 1) *
      (∑ p ∈ middleSignatures b xs.sum, rankUnit (through b xs E p Z)) =
        doubleFactor b * induced b.dual (kappa b xs.sum (cols E).sum) E (point Z) := by
  cases b <;> simp [middleSignatures,oddFree,doubleFactor]
  · exact bd_count h hn hz (Or.inl rfl)
  · simpa using cm_count h hn ht hz hq (Or.inl rfl)
  · exact bd_count h hn hz (Or.inr rfl)
  · simpa using cm_count h hn ht hz hq (Or.inr rfl)
  · exact cstar_count h hn ht hz hq rfl (he rfl)
  · exact dstar_count h hn ht hz hq rfl (he rfl)

end BMSZ.Homogeneous
