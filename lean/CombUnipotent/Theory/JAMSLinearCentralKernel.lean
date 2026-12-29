import CombUnipotent.Theory.JAMSVermaMap
import CombUnipotent.Theory.JAMSCharacterOrbits
import CombUnipotent.Theory.JAMSInvariantKernel

/-! # The actual type A character and its kernel in all coordinates -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Cartan Module

theorem basisChar_on {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (B :
    Basis (Fin n) ℂ V) {l : List ℤ} (hl : l.length = n) :
    onGenerator (Family.linear.verma n l) (basisChar B l) := by
  exact (onGenerator_transport (linearModel B) (Family.linear.verma n l)
    ((roots B (Equiv.refl _)).relations (flagWeight B l))
    (linear_verma_map B hl) (flagChar B l)).mpr (flagChar_on B l)

theorem linearChar_on {n : ℕ} {l : List ℤ} (hl : l.length = n) :
    onGenerator (Family.linear.verma n l) (linearChar n l) := by
  let B := Pi.basisFun ℂ (Fin n)
  exact (onGenerator_transport (linearModel B) (Family.linear.verma n l)
    ((roots B (Equiv.refl _)).relations (flagWeight B l))
    (linear_verma_map B hl) (flagChar B l)).mpr (flagChar_on B l)

theorem linear_kernel_character {n : ℕ} {l : List ℤ} (hl : l.length = n) (z : Subalgebra.center ℂ
    (Family.linear.U n)) :
    z.val ∈ Family.linear.kernel n l ↔ linearChar n l z = 0 := by
  let B := Pi.basisFun ℂ (Fin n)
  have hχ : onGenerator (Family.linear.verma n l) (linearChar n l) :=
    (onGenerator_transport (linearModel B) (Family.linear.verma n l)
      ((roots B (Equiv.refl _)).relations (flagWeight B l))
      (linear_verma_map B hl) (flagChar B l)).mpr (flagChar_on B l)
  rw [kernel_iff_fixed, linear_invariants_eq_center]
  simpa [z.property] using (onGenerator_zero (linear_verma_proper hl) hχ z)

theorem linear_kernel_center {n : ℕ} (l : List ℤ) (u : Family.linear.U n) :
    u ∈ Family.linear.kernel n l ↔ u ∈ Subalgebra.center ℂ (Family.linear.U n) ∧ u ∈
      Family.linear.verma n l := by
  rw [kernel_iff_fixed, linear_invariants_eq_center]

end BMSZ.Theory.Paper.JAMS.Family
