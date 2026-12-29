import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Finiteness.Finsupp

/-! # Evaluation along a divided root string -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.InverseString
open Module
open scoped Classical

theorem weights {V : Type} [AddCommGroup V] [Module ℂ V] (F : End ℂ V) (x : ℕ → V)
    (hi : Function.Injective F) (hs : ∀ n : ℕ, F (x (n+1)) = x n)
    (H : End ℂ V) (μ c : ℂ) (h0 : H (x 0) = μ • x 0)
    (hc : ∀ y, H (F y) = F (H y) + c • F y) :
  ∀ n : ℕ, H (x n) = (μ - (n : ℂ) * c) • x n :=
  by
    intro n
    induction n with
    | zero =>
        simpa using h0
    | succ n ih =>
        apply hi
        rw [map_smul, hs n]
        have h := hc (x (n + 1))
        rw [hs n, ih] at h
        calc
          F (H (x (n + 1))) = (μ - (n : ℂ) * c) • x n - c • x n := by
            rw [h]
            module
          _ = (μ - (n : ℂ) * c - c) • x n := by
            rw [← sub_smul]
          _ = (μ - ((n + 1 : ℕ) : ℂ) * c) • x n := by
            congr 1
            push_cast
            ring

theorem raising {V : Type} [AddCommGroup V] [Module ℂ V] (F : End ℂ V) (x : ℕ → V)
    (hi : Function.Injective F) (hs : ∀ n : ℕ, F (x (n+1)) = x n)
    (E H : End ℂ V) (μ : ℂ) (h0 : E (x 0) = 0)
    (hw : ∀ n : ℕ, H (x n) = (μ + 2 * (n : ℂ)) • x n)
    (hc : ∀ y, E (F y) = F (E y) + H y) :
  ∀ n : ℕ, E (x n) = (-((n : ℂ) * (μ + n + 1))) • x (n+1) :=
  by
    intro n
    induction n with
    | zero =>
        simpa using h0
    | succ n ih =>
        apply hi
        rw [map_smul, hs]
        have h := hc (x (n + 1))
        rw [hs, ih, hw] at h
        have h' : F (E (x (n + 1))) =
            (-((n : ℂ) * (μ + n + 1)) - (μ + 2 * ((n + 1 : ℕ) : ℂ))) • x (n + 1) := by
          rw [sub_smul]
          rw [eq_sub_iff_add_eq]
          exact h.symm
        rw [h']
        apply congrArg (fun z : ℂ => z • x (n + 1))
        push_cast
        ring

theorem cutoff (μ : ℂ) :
  ∃ m : ℕ, ∀ n : ℕ, m ≤ n → -((n : ℂ) * (μ + n + 1)) ≠ 0 :=
  by
    by_cases h : ∃ k : ℕ, μ + (k : ℂ) + 1 = 0
    · rcases h with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      intro n hn
      apply neg_ne_zero.mpr
      apply mul_ne_zero
      · apply Nat.cast_ne_zero.mpr
        omega
      · intro hzero
        have hkn : (n : ℂ) = (k : ℂ) :=
          add_left_cancel (add_right_cancel (hzero.trans hk.symm))
        have hnk : n = k := Nat.cast_injective hkn
        omega
    · refine ⟨1, ?_⟩
      intro n hn
      apply neg_ne_zero.mpr
      apply mul_ne_zero
      · apply Nat.cast_ne_zero.mpr
        omega
      · intro hzero
        apply h
        exact ⟨n, hzero⟩

theorem off_string {V : Type} [AddCommGroup V] [Module ℂ V] (F : End ℂ V) (x : ℕ → V)
    (hi : Function.Injective F) (hs : ∀ n : ℕ, F (x (n+1)) = x n)
    (A : Set (End ℂ V)) (ha : ∀ g ∈ A, g (x 0) = 0)
    (hc : ∀ g ∈ A, F * g - g * F ∈ A) (hn : ∃ k : ℕ, ∀ g ∈ A,
      ((fun z : End ℂ V ↦ F * z - z * F)^[k]) g = 0) :
  ∀ n : ℕ, ∀ g ∈ A, g (x n) = 0 :=
  by
    intro n
    induction n with
    | zero =>
        intro g hg
        exact ha g hg
    | succ n ih =>
        intro g hg
        let d : End ℂ V → End ℂ V := fun z => F * z - z * F
        have H : ∀ (k : ℕ) (g : End ℂ V), g ∈ A →
            (d^[k]) g = 0 → g (x (n + 1)) = 0 := by
          intro k
          induction k with
          | zero =>
              intro g hg h
              have hg0 : g = 0 := by simpa using h
              simp [hg0]
          | succ k ihk =>
              intro g hg h
              have hdA : d g ∈ A := by
                change (F * g - g * F) ∈ A
                exact hc g hg
              have hiter : (d^[k]) (d g) = 0 := by
                first
                | simpa only [Function.iterate_succ_apply] using h
                | simpa only [Function.iterate_succ_apply'] using h
              have hdg : (d g) (x (n + 1)) = 0 := ihk (d g) hdA hiter
              change F (g (x (n + 1))) - g (F (x (n + 1))) = 0 at hdg
              rw [hs n, ih g hg, sub_zero] at hdg
              exact hi (by simpa using hdg)
        obtain ⟨k, hk⟩ := hn
        have hk' := hk g hg
        change (d^[k]) g = 0 at hk'
        exact H k g hg hk'

end BMSZ.Counting.Continuation.AV.InverseString
