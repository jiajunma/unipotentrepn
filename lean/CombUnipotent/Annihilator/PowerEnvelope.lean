import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.Tactic.Module
import Mathlib.Algebra.Module.LinearMap.End

/-! # Saturating a finite space by a locally nilpotent operator -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.PowerEnvelope
open Module
open scoped Classical

theorem uniform {k V : Type} [Field k] [AddCommGroup V] [Module k V] (F : End k V) (U : Submodule k V)
    (hf : U.FG) (hn : ∀ x ∈ U, ∃ n : ℕ, (F^n) x = 0) :
  ∃ m : ℕ, ∀ n : ℕ, m ≤ n → ∀ x ∈ U, (F^n) x = 0 :=
  by
    obtain ⟨s, rfl⟩ := hf
    choose j hj using fun x : s => hn x (Submodule.subset_span x.2)
    refine ⟨Finset.univ.sup j, fun n hmn x hx => ?_⟩
    have hle : Submodule.span k (↑s : Set V) ≤ LinearMap.ker (F ^ n) := by
      apply Submodule.span_le.mpr
      intro y hy
      have hy' : y ∈ s := hy
      let ys : s := ⟨y, hy'⟩
      have hjm : j ys ≤ Finset.univ.sup j :=
        Finset.le_sup (Finset.mem_univ ys)
      have hjn : j ys ≤ n := le_trans hjm hmn
      have hpow : F ^ n = F ^ (n - j ys) * F ^ j ys := by
        rw [← pow_add, Nat.sub_add_cancel hjn]
      have hy0 : (F ^ j ys) y = 0 := hj ys
      change (F ^ n) y = 0
      rw [hpow, Module.End.mul_apply, hy0, map_zero]
    exact LinearMap.mem_ker.mp (hle hx)

theorem finite {k V : Type} [Field k] [AddCommGroup V] [Module k V] (F : End k V) (U : Submodule k V)
    (hf : U.FG) (m : ℕ) (hm : ∀ n : ℕ, m ≤ n → ∀ x ∈ U, (F^n) x = 0) :
  (Submodule.span k {y | ∃ (n : ℕ) (x : V), x ∈ U ∧ (F^n) x = y}).FG :=
  by
    have hEq :
        Submodule.span k {y | ∃ (n : ℕ) (x : V), x ∈ U ∧ (F ^ n) x = y} =
          ⨆ n : Fin m, U.map (F ^ n.val) := by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        intro y hy
        rcases hy with ⟨n, x, hx, rfl⟩
        by_cases h : n < m
        · exact (le_iSup (fun n : Fin m => U.map (F ^ n.val)) ⟨n, h⟩) ⟨x, hx, rfl⟩
        · rw [hm n (Nat.le_of_not_lt h) x hx]
          exact Submodule.zero_mem _
      · apply iSup_le
        intro n y hy
        rcases hy with ⟨x, hx, rfl⟩
        exact Submodule.subset_span ⟨n.val, x, hx, rfl⟩
    rw [hEq]
    exact Submodule.fg_iSup _ (fun n ↦ hf.map _)

theorem stable {k V : Type} [Field k] [AddCommGroup V] [Module k V] (F : End k V) (U : Submodule k V) :
  ∀ y ∈ (Submodule.span k {y | ∃ (n : ℕ) (x : V), x ∈ U ∧ (F^n) x = y}), F y ∈ (Submodule.span k {y | ∃ (n : ℕ) (x : V), x ∈ U ∧ (F^n) x = y}) :=
  by
    intro y hy
    have hmap :
        Submodule.span k {y | ∃ (n : ℕ) (x : V), x ∈ U ∧ (F ^ n) x = y} ≤
          (Submodule.span k {y | ∃ (n : ℕ) (x : V), x ∈ U ∧ (F ^ n) x = y}).comap F := by
      apply Submodule.span_le.mpr
      intro z hz
      rcases hz with ⟨n, x, hxU, hzx⟩
      change F z ∈ Submodule.span k {y | ∃ (n : ℕ) (x : V), x ∈ U ∧ (F ^ n) x = y}
      subst z
      refine Submodule.subset_span ⟨n + 1, x, hxU, ?_⟩
      rw [pow_succ', Module.End.mul_apply]
    exact hmap hy

theorem cartan {k V : Type} [Field k] [AddCommGroup V] [Module k V] (F : End k V) (U : Submodule k V)
    (W : Submodule k V) (hi : U ≤ W) (hf : ∀ y ∈ W, F y ∈ W)
    (H : End k V) (c : k) (hc : ∀ y, H (F y) = F (H y) + c • F y)
    (hu : ∀ y ∈ U, H y ∈ U) :
  ∀ y ∈ (Submodule.span k {y | ∃ (n : ℕ) (x : V), x ∈ U ∧ (F^n) x = y}), H y ∈ W :=
  by
    have hgen : ∀ (n : ℕ) (x : V), x ∈ U → (F ^ n) x ∈ W ∧ H ((F ^ n) x) ∈ W := by
      intro n x hx
      induction n with
      | zero =>
          rw [pow_zero]
          change x ∈ W ∧ H x ∈ W
          exact ⟨hi hx, hi (hu x hx)⟩
      | succ n ih =>
          rcases ih with ⟨hFn, hHn⟩
          have hFnext : F ((F ^ n) x) ∈ W := hf _ hFn
          constructor
          · rw [pow_succ', Module.End.mul_apply]
            exact hFnext
          · rw [pow_succ', Module.End.mul_apply, hc]
            exact W.add_mem (hf _ hHn) (W.smul_mem c hFnext)
    have hle : Submodule.span k {y : V | ∃ (n : ℕ) (x : V), x ∈ U ∧ (F ^ n) x = y} ≤ W.comap H := by
      apply Submodule.span_le.mpr
      intro y hy
      rcases hy with ⟨n, x, hx, rfl⟩
      change H ((F ^ n) x) ∈ W
      exact (hgen n x hx).2
    intro y hy
    have hy' : y ∈ W.comap H := hle hy
    change H y ∈ W at hy'
    exact hy'

theorem nilradical {k V : Type} [Field k] [AddCommGroup V] [Module k V] (F : End k V) (U : Submodule k V)
    (W : Submodule k V) (hi : U ≤ W) (hf : ∀ y ∈ W, F y ∈ W)
    (A : Set (End k V)) (hu : ∀ g ∈ A, ∀ y ∈ U, g y ∈ U)
    (hc : ∀ g ∈ A, g * F - F * g ∈ A) :
  ∀ g ∈ A, ∀ y ∈ (Submodule.span k {y | ∃ (n : ℕ) (x : V), x ∈ U ∧ (F^n) x = y}), g y ∈ W :=
  by
    have hpow : ∀ (n : ℕ) (g : End k V), g ∈ A → ∀ (x : V), x ∈ U → g ((F ^ n) x) ∈ W := by
      intro n
      induction n with
      | zero =>
          intro g hg x hx
          have h0 : g x ∈ W := hi (hu g hg x hx)
          simpa using h0
      | succ n ih =>
          intro g hg x hx
          have hcomm : (g * F - F * g) ((F ^ n) x) ∈ W :=
            ih (g * F - F * g) (hc g hg) x hx
          have hFg : F (g ((F ^ n) x)) ∈ W :=
            hf _ (ih g hg x hx)
          have hadd :
              (g * F - F * g) ((F ^ n) x) + F (g ((F ^ n) x)) ∈ W :=
            W.add_mem hcomm hFg
          have heq :
              (g * F - F * g) ((F ^ n) x) + F (g ((F ^ n) x)) =
                g ((F ^ (n + 1)) x) := by
            change (g (F ((F ^ n) x)) - F (g ((F ^ n) x))) +
                F (g ((F ^ n) x)) = g ((F ^ (n + 1)) x)
            rw [pow_succ', Module.End.mul_apply, sub_add_cancel]
          rw [heq] at hadd
          exact hadd
    intro g hg y hy
    have hle :
        Submodule.span k {z : V | ∃ (n : ℕ) (x : V), x ∈ U ∧ (F ^ n) x = z} ≤
          W.comap g := by
      apply Submodule.span_le.mpr
      intro z hz
      rcases hz with ⟨n, x, hx, rfl⟩
      change g ((F ^ n) x) ∈ W
      exact hpow n g hg x hx
    have hy' := hle hy
    simpa using hy'

end BMSZ.Counting.Continuation.AV.PowerEnvelope
