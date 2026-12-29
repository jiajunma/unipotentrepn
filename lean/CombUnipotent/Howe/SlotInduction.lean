import CombUnipotent.Analysis.IntegralFockDegree
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Induction on a homogeneous polynomial slot

Euler's identity reduces the positive degrees to multiplication by
individual coordinates. There is no nonemptiness hypothesis on the
set of variables.
-/

noncomputable section
namespace BMSZ.Howe
open MvPolynomial Analysis.SectionTen.Moment.Fock

theorem slot_induction {ι : Type} [Fintype ι] (A : ℕ → Submodule ℂ (Pol ι))
    (h1 : (1 : Pol ι) ∈ A 0)
    (hX : ∀ d p, p ∈ A d → ∀ i, p * X i ∈ A (d+1)) (d : ℕ) :
    Slot ι d ≤ A d := by
  induction d with
  | zero =>
    rw [Slot, homogeneousSubmodule_zero, Submodule.one_le]
    exact h1
  | succ d ih =>
    intro p hp
    have h := (mem_homogeneousSubmodule _ _).mp hp
    have hn : ((d+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    apply ((A (d+1)).smul_mem_iff hn).mp
    rw [Nat.cast_smul_eq_nsmul, ← h.sum_X_mul_pderiv]
    refine (A (d+1)).sum_mem fun i _ ↦ ?_
    rw [mul_comm]
    exact hX d _ (ih ((mem_homogeneousSubmodule _ _).mpr h.pderiv)) i

end BMSZ.Howe
