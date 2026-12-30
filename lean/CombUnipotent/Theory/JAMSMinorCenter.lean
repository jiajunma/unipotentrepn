import CombUnipotent.Theory.JAMSMonomialIdeal
import CombUnipotent.Theory.JAMSLinearAnnihilator

/-! # The full center on the initial vector and its cyclic span -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ BMSZ.Theory BMSZ.Orbit
open BMSZ.Theory.Paper.JAMS
open BMSZ.Theory.Paper.JAMS.Quadratic
open UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem initial_center {m : ℕ} (z : Subalgebra.center ℂ (Family.linear.U (m + 1))) :
    monomialAction (m + 1) z.val (initialVector m) = Family.linearChar (m + 1) (singletonFirst
      m) z • (initialVector m) := by
  have h := initial_verma (Family.linearChar_on (singleton_length m) z)
  rw [map_sub, AlgHom.commutes, LinearMap.sub_apply] at h
  exact sub_eq_zero.mp h

theorem initial_center_cyclic {m : ℕ} (z : Subalgebra.center ℂ (Family.linear.U (m + 1))) (a :
    Family.linear.U (m + 1)) :
    monomialAction (m + 1) z.val (monomialAction (m + 1) a (initialVector m)) = monomialAction
      (m + 1) a (monomialAction (m + 1) z.val (initialVector m)) := by
  have h : a * z.val = z.val * a :=
    Subalgebra.mem_center_iff.mp z.property a
  calc
    monomialAction (m + 1) z.val
        (monomialAction (m + 1) a (initialVector m)) =
        monomialAction (m + 1) (z.val * a) (initialVector m) := by
          rw [map_mul, Module.End.mul_apply]
    _ = monomialAction (m + 1) (a * z.val) (initialVector m) := by
          rw [h]
    _ = monomialAction (m + 1) a
          (monomialAction (m + 1) z.val (initialVector m)) := by
          rw [map_mul, Module.End.mul_apply]

theorem initial_center_mem {m : ℕ} (z : Subalgebra.center ℂ (Family.linear.U (m + 1))) :
    z.val ∈ initialIdeal m ↔ monomialAction (m + 1) z.val (initialVector m) = 0 := by
  constructor
  · intro h
    simpa only [map_one, Module.End.one_apply] using (mem_initial_ideal.mp h 1)
  · intro h
    apply mem_initial_ideal.mpr
    intro a
    rw [← Module.End.mul_apply, ← map_mul,
      ← Subalgebra.mem_center_iff.mp z.property a, map_mul,
      Module.End.mul_apply, h, map_zero]

theorem initial_center_reflects {m : ℕ} (z : Subalgebra.center ℂ (Family.linear.U (m + 1))) (h :
    z.val ∈ initialIdeal m) :
    Family.linearChar (m + 1) (singletonFirst m) z = 0 := by
  have h₁ := initial_verma (Family.linearChar_on (singleton_length m) z)
  have h₂ := mem_initial_ideal.mp h 1
  simp [map_one, Module.End.one_apply] at h₂
  rw [map_sub, AlgHom.commutes, LinearMap.sub_apply] at h₁
  have he : Family.linearChar (m + 1) (singletonFirst m) z • initialVector m = 0 :=
    (sub_eq_zero.mp h₁).symm.trans h₂
  exact (smul_eq_zero.mp he).resolve_right (initial_nonzero m)

theorem initial_maximal_of_over {m : ℕ} {χ : TypeAPacket.Character (Family.linear.U (m + 1))} (ho :
    TypeAPacket.Over χ (initialIdeal m)) :
    initialIdeal m ≤ TypeAPacket.maximal (Family.duflo Family.linear (m + 1)) χ := by
  exact Family.le_maximal (f := Family.linear) (n := m + 1) χ (initial_proper m) ho

theorem initial_shifted_center {m : ℕ} (z : Subalgebra.center ℂ (Family.linear.U (m + 1))) :
    z.val - algebraMap ℂ (Family.linear.U (m + 1)) (Family.linearChar (m + 1) (singletonFirst m)
      z) ∈ initialIdeal m := by
  let w := z - algebraMap ℂ (Subalgebra.center ℂ (Family.linear.U (m + 1)))
    (Family.linearChar (m + 1) (singletonFirst m) z)
  have hw : monomialAction (m + 1) w.val (initialVector m) = 0 :=
    initial_verma (Family.linearChar_on (singleton_length m) z)
  change w.val ∈ initialIdeal m
  apply mem_initial_ideal.mpr
  intro a
  rw [← Module.End.mul_apply, ← map_mul,
    ← Subalgebra.mem_center_iff.mp w.property a, map_mul,
    Module.End.mul_apply, hw, map_zero]

theorem initial_verma_kernel {m : ℕ} (z : Subalgebra.center ℂ (Family.linear.U (m + 1))) (h :
    Family.linearChar (m + 1) (singletonFirst m) z = 0) :
    z.val ∈ Family.linear.verma (m + 1) (singletonFirst m) := by
  have hv := Family.linearChar_on (singleton_length m) z
  rw [h, map_zero, sub_zero] at hv
  exact hv

theorem killed_initial_of_le {m : ℕ} {l : List ℤ} (hl : l.length = m + 1) {V : Type} [AddCommGroup
    V] [Module ℂ V] [Nontrivial V] {d : Family.linear.U (m + 1) →ₐ[ℂ] Module.End ℂ V} (hd :
    Family.Killed l d) (hi : initialIdeal m ≤ TypeAPacket.maximal (Family.duflo Family.linear (m +
    1)) (Family.linearChar (m + 1) l)) {u : Family.linear.U (m + 1)} (hu : u ∈ initialIdeal m) :
    d u = 0 := by
  ext v
  exact (Family.linear_killed_vectors hl d).mp hd u (hi hu) v

end BMSZ.Theory.Paper.JAMS.Minimal
