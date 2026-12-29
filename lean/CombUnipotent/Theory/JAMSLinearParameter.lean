import CombUnipotent.Theory.JAMSLinearStrings
import CombUnipotent.Theory.JAMSLinearCentralKernel

/-! # Evaluation of the center at every valid half-neutral parameter -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Orbit BMSZ.Theory BMSZ.Counting.ComplexGroups

theorem partition_kernel_character {n : ℕ} {xs : DualPart} (h : Valid .A n xs) (z :
    Subalgebra.center ℂ (Family.linear.U n)) :
    z.val ∈ Family.linear.kernel n (linearValues xs) ↔ linearChar n (linearValues xs) z = 0 := by exact linear_kernel_character (linearValues_valid h) z

theorem partition_character_unique {n : ℕ} {xs : DualPart} (h : Valid .A n xs) :
    ∃! χ : Subalgebra.center ℂ (Family.linear.U n) →ₐ[ℂ] ℂ, onGenerator (Family.linear.verma n
      (linearValues xs)) χ := by
  exact linear_character_unique (linearValues_valid h)

theorem linear_killed_central {n : ℕ} {l : List ℤ} (hl : l.length = n) {V : Type} [AddCommGroup V]
    [Module ℂ V] {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ V} (hd : Killed l d) (z :
    Subalgebra.center ℂ (Family.linear.U n)) (v : V) :
    d z.val v = linearChar n l z • v := by
  rcases hd with ⟨I, hI, hkill⟩
  let w : Subalgebra.center ℂ (Family.linear.U n) :=
    z - algebraMap ℂ (Subalgebra.center ℂ (Family.linear.U n)) (linearChar n l z)
  have hw : linearChar n l w = 0 := by
    change linearChar n l
      (z - algebraMap ℂ (Subalgebra.center ℂ (Family.linear.U n))
        (linearChar n l z)) = 0
    rw [map_sub, (linearChar n l).commutes] <;> simp
  have hwI : w.val ∈ I :=
    hI.1.2.1 ((linear_kernel_character hl w).mpr hw)
  have hzero := hkill w.val hwI v
  change d (z.val - algebraMap ℂ (Family.linear.U n) (linearChar n l z)) v = 0 at hzero
  rw [map_sub, AlgHom.commutes, LinearMap.sub_apply] at hzero
  simpa using sub_eq_zero.mp hzero

theorem linear_over_difference {n : ℕ} {l : List ℤ} (hl : l.length = n) {I : TwoSidedIdeal
    (Family.linear.U n)} (hI : Over l I) (z : Subalgebra.center ℂ (Family.linear.U n)) :
    z.val - algebraMap ℂ (Family.linear.U n) (linearChar n l z) ∈ I := by
  let w := z - algebraMap ℂ (Subalgebra.center ℂ (Family.linear.U n)) (linearChar n l z)
  have hw : linearChar n l w = 0 := by
    change linearChar n l (z - algebraMap ℂ (Subalgebra.center ℂ (Family.linear.U n)) (linearChar n l z)) = 0
    rw [map_sub, (linearChar n l).commutes] <;> simp
  exact hI.2.1 ((linear_kernel_character hl w).mpr hw)

end BMSZ.Theory.Paper.JAMS.Family
