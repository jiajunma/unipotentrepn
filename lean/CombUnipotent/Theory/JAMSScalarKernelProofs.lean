import CombUnipotent.Theory.JAMSCharacter
import CombUnipotent.Unitary.Infinitesimal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Multiset.Sort

/-! # The sum of the linear rho coordinates -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.SplitCenter
open BMSZ.Theory BMSZ.Theory.Paper.JAMS BMSZ.Orbit
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem linear_rho_sum (n : ℕ) :
    (∑ i : Fin n, Family.linear.twiceRho n i.val) = 0 := by
  let f : Fin n → ℤ := fun i ↦ Family.linear.twiceRho n i.val
  have hrev : ∀ i : Fin n, f (Fin.revPerm i) = -f i := by
    intro i
    change (n : ℤ) - 1 - 2 * (i.rev.val : ℤ) =
      -((n : ℤ) - 1 - 2 * (i.val : ℤ))
    rw [Fin.val_rev]
    have hi := i.isLt
    omega
  have h : (∑ i : Fin n, f i) = -(∑ i : Fin n, f i) := by
    calc
      (∑ i : Fin n, f i) = ∑ i : Fin n, f (Fin.revPerm i) :=
        (Equiv.sum_comp Fin.revPerm f).symm
      _ = ∑ i : Fin n, -f i := by simp only [hrev]
      _ = -(∑ i : Fin n, f i) := by rw [Finset.sum_neg_distrib]
  change (∑ i : Fin n, f i) = 0
  omega

end BMSZ.Theory.Paper.JAMS.SplitCenter
