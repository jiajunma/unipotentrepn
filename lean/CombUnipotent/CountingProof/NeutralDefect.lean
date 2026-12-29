import CombUnipotent.CountingProof.NeutralDescent

/-! # The defect on the filtration of the highest weight space

Suppose the defect bU − Ua itself intertwines a and b. Its restriction
to the kernel of a raises the filtration by the images of powers.
The scalar in the telescoping identity is invertible in characteristic zero.
-/

noncomputable section

namespace BMSZ.Counting.Neutral
open LinearMap Module
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

variable {a : Module.End ℂ V} {b : Module.End ℂ W} {U : V →ₗ[ℂ] W}

theorem defect_power (hd : ∀ x, b (difference a b U x) = difference a b U (a x))
    (r : ℕ) (x : V) :
    (b^(r+1)) (U x) - U ((a^(r+1)) x) =
      ((r : ℂ) + 1) • difference a b U ((a^r) x) := by
  induction r with
  | zero => simp [difference_apply]
  | succ r ih =>
    calc
      _ = b ((b^(r+1)) (U x) - U ((a^(r+1)) x)) + difference a b U ((a^(r+1)) x) := by
        rw [pow_step b (r+1), pow_step a (r+1), map_sub, difference_apply]
        abel
      _ = _ := by
        rw [ih, map_smul, hd, ← pow_step, Nat.cast_succ]
        module

theorem defect_level (hd : ∀ x, b (difference a b U x) = difference a b U (a x))
    {x : V} (hx : a x = 0) {r : ℕ} (hr : x ∈ LinearMap.range (a^r)) :
    difference a b U x ∈ LinearMap.range (b^(r+1)) := by
  obtain ⟨y, rfl⟩ := hr
  have h := defect_power hd r y
  rw [pow_step a r, hx, map_zero, sub_zero] at h
  have hc : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  refine ⟨((r : ℂ) + 1)⁻¹ • U y, ?_⟩
  rw [map_smul, h, inv_smul_smul₀ hc]
end BMSZ.Counting.Neutral
