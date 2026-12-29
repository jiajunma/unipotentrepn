import Mathlib.RingTheory.OreLocalization.Ring
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Logic.Function.Iterate

/-! # Ore denominators from finite adjoint paths -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.OrePowers
open OreLocalization
open scoped Classical

theorem ad_from_finite_path {A : Type} [Ring A] (f : A) (c : ℕ → A)
    (step : ∀ j, (j+1) • c (j+1) = f*c j - c j*f)
    (n : ℕ) (hn : c n = 0) :
  (fun z : A ↦ f*z-z*f)^[n] (c 0) = 0 :=
  by
    have h : ∀ j : ℕ, ∃ m : ℕ, (fun z : A ↦ f * z - z * f)^[j] (c 0) = m • c j := by
      intro j
      induction j with
      | zero =>
          refine ⟨1, ?_⟩
          simp
      | succ j ih =>
          obtain ⟨m, hm⟩ := ih
          refine ⟨m * (j + 1), ?_⟩
          rw [Function.iterate_succ_apply', hm]
          change f * (m • c j) - (m • c j) * f = (m * (j + 1)) • c (j + 1)
          rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← step j, ← mul_smul]
    obtain ⟨m, hm⟩ := h n
    rw [hn, smul_zero] at hm
    exact hm

theorem common_power {A : Type} [Ring A] (f : A)
    (hnil : ∀ x : A, ∃ k : ℕ, (fun z : A ↦ f*z-z*f)^[k] x = 0)
    (divide : ∀ (k : ℕ) (x : A), (fun z : A ↦ f*z-z*f)^[k] x = 0 →
      ∀ n : ℕ, ∃ y : A, f^(k+n)*x = y*f^n)
    (x : A) (s : Submonoid.powers f) :
  ∃ (u : Submonoid.powers f) (y : A), u.val*x = y*s.val :=
  by
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp s.prop
    obtain ⟨k, hk⟩ := hnil x
    obtain ⟨y, hy⟩ := divide k x hk n
    refine ⟨⟨f ^ (k + n), (Submonoid.mem_powers_iff _ _).mpr ⟨k + n, rfl⟩⟩, y, ?_⟩
    change f ^ (k + n) * x = y * s.val
    rw [← hn]
    exact hy

theorem weak_cancel {A : Type} [Ring A] (f : A)
    (hnil : ∀ x : A, ∃ k : ℕ, (fun z : A ↦ f*z-z*f)^[k] x = 0)
    (cancel : ∀ (k : ℕ) (x : A), (fun z : A ↦ f*z-z*f)^[k] x = 0 →
      ∀ n : ℕ, x*f^n = 0 → f^(k+n)*x = 0)
    (x y : A) (s : Submonoid.powers f) (h : x*s.val = y*s.val) :
  ∃ u : Submonoid.powers f, u.val*x = u.val*y :=
  by
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp s.prop
    obtain ⟨k, hk⟩ := hnil (x - y)
    have hmul : (x - y) * f ^ n = 0 := by
      rw [hn, sub_mul, h, sub_self]
    have hzero := cancel k (x - y) hk n hmul
    refine ⟨⟨f ^ (k + n), (Submonoid.mem_powers_iff _ _).mpr ⟨k + n, rfl⟩⟩, ?_⟩
    change f ^ (k + n) * x = f ^ (k + n) * y
    apply sub_eq_zero.mp
    rw [← mul_sub, hzero]

end BMSZ.Counting.Continuation.AV.OrePowers
