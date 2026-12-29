import CombUnipotent.Theory.JAMSLinearCentralKernel
import CombUnipotent.Theory.JAMSLinearWeyl

/-! # Independence of the coordinate flag and recovery of the Weyl orbit from the kernel -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Cartan Module

theorem basisChar_eq_linearChar {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional
    ℂ V] (B : Basis (Fin n) ℂ V) {l : List ℤ} (hl : l.length = n) :
    basisChar B l = linearChar n l := by
  exact (linear_character_unique hl).unique (basisChar_on B hl) (linearChar_on hl)

theorem linear_character_iff {n : ℕ} {l : List ℤ} (hl : l.length = n) (χ : Subalgebra.center ℂ
    (Family.linear.U n) →ₐ[ℂ] ℂ) :
    onGenerator (Family.linear.verma n l) χ ↔ χ = linearChar n l := by
  constructor
  · intro h
    exact (linear_character_unique hl).unique h (linearChar_on hl)
  · intro h
    rw [h]
    exact linearChar_on hl

theorem linear_kernel_iff {n : ℕ} {l : List ℤ} (hl : l.length = n) (u : Family.linear.U n) :
    u ∈ Family.linear.kernel n l ↔ ∃ z : Subalgebra.center ℂ (Family.linear.U n), z.val = u ∧
      linearChar n l z = 0 := by
  constructor
  · intro hu
    have hcenter := (linear_kernel_center l u).mp hu
    let z : Subalgebra.center ℂ (Family.linear.U n) := ⟨u, hcenter.1⟩
    refine ⟨z, rfl, ?_⟩
    exact (linear_kernel_character hl z).mp hu
  · rintro ⟨z, rfl, hz⟩
    exact (linear_kernel_character hl z).mpr hz

theorem linear_kernel_eq_iff {n : ℕ} {l k : List ℤ} (hl : l.length = n) (hk : k.length = n) :
    Family.linear.kernel n l = Family.linear.kernel n k ↔ ∃ g : Equiv.Perm (Fin n), ∀ i : Fin n,
      l.getD (g i).val 0 = k.getD i.val 0 := by
  rw [← linearChar_eq_iff n l k]
  constructor
  · intro h
    apply DFunLike.ext
    intro z
    let w : Subalgebra.center ℂ (Family.linear.U n) :=
      z - algebraMap ℂ (Subalgebra.center ℂ (Family.linear.U n)) (linearChar n l z)
    have hw : linearChar n l w = 0 := by
      dsimp [w]
      rw [map_sub, AlgHom.commutes]
      simp
    have hwl : w.val ∈ Family.linear.kernel n l :=
      (linear_kernel_character (n := n) (l := l) hl w).mpr hw
    have hwk : w.val ∈ Family.linear.kernel n k := by
      rw [← h]
      exact hwl
    have hk0 := (linear_kernel_character (n := n) (l := k) hk w).mp hwk
    have hzero : linearChar n k z - linearChar n l z = 0 := by
      dsimp [w] at hk0
      rw [map_sub, AlgHom.commutes] at hk0
      simpa using hk0
    exact (sub_eq_zero.mp hzero).symm
  · intro hchar
    ext u
    by_cases hu : u ∈ Subalgebra.center ℂ (Family.linear.U n)
    · let z : Subalgebra.center ℂ (Family.linear.U n) := ⟨u, hu⟩
      change z.val ∈ Family.linear.kernel n l ↔ z.val ∈ Family.linear.kernel n k
      rw [linear_kernel_character (n := n) (l := l) hl z,
        linear_kernel_character (n := n) (l := k) hk z, hchar]
    · constructor
      · intro h
        exact (hu ((linear_kernel_center l u).mp h).1).elim
      · intro h
        exact (hu ((linear_kernel_center k u).mp h).1).elim

end BMSZ.Theory.Paper.JAMS.Family
