import CombUnipotent.Annihilator.RootStringStep
import CombUnipotent.Annihilator.RootStringTop

/-! # The full integral string and the opposite weight
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.StringOperator
open Module
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A primitive vector of weight r generates nonzero vectors down to
weight -r. The following lowering step is primitive if it is nonzero. -/
theorem primitive_string (H E F : End ℂ V) (r : ℕ) (v : V)
    (hef : ∀ y : V, E (F y) = F (E y) + H y)
    (hf : ∀ y : V, H (F y) = F (H y) + (-2 : ℂ) • F y)
    (hv : v ≠ 0) (he : E v = 0) (hw : H v = (r : ℂ) • v) :
    (∀ n : ℕ, n ≤ r → (F^n) v ≠ 0) ∧ E ((F^(r+1)) v) = 0 := by
  have h (n : ℕ) : H ((F^n) v) = ((r : ℂ) - 2 * (n : ℂ)) • ((F^n) v) := by
    rw [string_weight H F r (-2) hf v hw n]
    congr 1
    ring
  have step := sl2_step H E F r hef v he h
  constructor
  · intro n
    induction n with
    | zero => intro _; simpa using hv
    | succ n ih =>
      intro hn hz
      have hc : ((n : ℂ) + 1) ≠ 0 := by
        rw [← Nat.cast_succ]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hd : (r : ℂ) - n ≠ 0 :=
        sub_ne_zero.mpr (fun e ↦ (Nat.ne_of_lt hn) (Nat.cast_injective e.symm))
      apply smul_ne_zero (mul_ne_zero hc hd) (ih (Nat.le_of_succ_le hn))
      rw [← step n, hz, map_zero]
  · rw [step r, sub_self, mul_zero, zero_smul]

/-- The reflected weight can be reached without assuming finite dimension. -/
theorem opposite_power (H E F : End ℂ V) (m : ℕ)
    (hef : ∀ y : V, E (F y) = F (E y) + H y)
    (he : ∀ y : V, H (E y) = E (H y) + (2 : ℂ) • E y)
    (hf : ∀ y : V, H (F y) = F (H y) + (-2 : ℂ) • F y)
    (x : V) (hx : x ≠ 0) (hw : H x = (m : ℂ) • x) (hn : x ∈ E.maxGenEigenspace 0) :
    ∃ k : ℕ, (F^(k+m)) ((E^k) x) ≠ 0 := by
  obtain ⟨k, hne, hz, ht⟩ := primitive_above H E m he x hx hw hn
  have hu : H ((E^k) x) = ((m + k * 2 : ℕ) : ℂ) • ((E^k) x) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using ht
  exact ⟨k, (primitive_string H E F (m + k * 2) _ hef hf hne hz hu).1 _ (by omega)⟩

end BMSZ.Counting.Continuation.AV.StringOperator
