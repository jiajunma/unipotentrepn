import CombUnipotent.CountingProof.NeutralNilpotent

/-! # Reducing the length of a lowering string

For a vector x killed by E, the commutator identity for E and a
power of F holds without an eigenvector hypothesis. If the string
ends at position r with r positive, subtracting Hx/r shortens it.
-/

noncomputable section

namespace BMSZ.Counting.Neutral
open LinearMap Module
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem pow_step (T : Module.End ℂ V) (r : ℕ) (x : V) :
    (T^(r+1)) x = T ((T^r) x) := by
  rw [pow_succ', Module.End.mul_eq_comp, comp_apply]

theorem raise_string (A : Triple V) {x : V} (hx : A.E x = 0) (r : ℕ) :
    A.E ((A.F^(r+1)) x) = ((r : ℂ) + 1) • (A.F^r) (A.H x - (r : ℂ) • x) := by
  induction r with
  | zero =>
    have h := A.ef x
    simpa [hx] using h
  | succ r ih =>
    have u := sub_eq_iff_eq_add.mp (A.ef ((A.F^(r+1)) x))
    have v := sub_eq_iff_eq_add.mp (commute_power A.H A.F (-2) A.hf (r+1) x)
    rw [pow_step A.F (r+1), u, v, ih]
    simp only [Nat.cast_succ, map_sub, map_smul, pow_step]
    module

def adjust (A : Triple V) (r : ℕ) (x : V) := x - (r : ℂ)⁻¹ • A.H x

theorem adjust_highest (A : Triple V) {x : V} (hx : A.E x = 0) (r : ℕ) :
    A.E (adjust A r x) = 0 := by
  have h := A.he x
  rw [hx, map_zero, smul_zero, zero_sub, neg_eq_zero] at h
  rw [adjust, map_sub, map_smul, hx, h, smul_zero, sub_zero]

theorem adjust_shortens (A : Triple V) {x : V} (hx : A.E x = 0) {r : ℕ} (hr : r ≠ 0)
    (hf : (A.F^(r+1)) x = 0) : (A.F^r) (adjust A r x) = 0 := by
  have h := raise_string A hx r
  rw [hf, map_zero] at h
  have hc : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  have e := (smul_eq_zero.mp h.symm).resolve_left hc
  rw [map_sub, map_smul, sub_eq_zero] at e
  rw [adjust, map_sub, map_smul, e, inv_smul_smul₀ (by exact_mod_cast hr : (r : ℂ) ≠ 0),
    sub_self]

theorem highest_and_lowest (A : Triple V) {x : V} (hx : A.E x = 0) (hf : A.F x = 0) :
    A.H x = 0 := by rw [← A.ef, hx, hf, map_zero, map_zero, sub_zero]
end BMSZ.Counting.Neutral
