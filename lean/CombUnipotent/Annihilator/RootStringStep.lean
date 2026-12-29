import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring

/-! # Commutator stability and the raising coefficient along a finite root string
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.StringOperator
open Module
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem commutator_stable (A B : End ℂ V)
    (hc : ∀ v ∈ A.maxGenEigenspace 0, (A * B - B * A) v ∈ A.maxGenEigenspace 0)
    (v : V) (hv : v ∈ A.maxGenEigenspace 0) :
  B v ∈ A.maxGenEigenspace 0 := by
  have hk (u : V) : u ∈ A.maxGenEigenspace 0 ↔ ∃ k : ℕ, (A ^ k) u = 0 := by
    rw [Module.End.mem_maxGenEigenspace]
    simp only [zero_smul, sub_zero]
  obtain ⟨k, hkA⟩ := (hk v).mp hv
  have aux : ∀ k : ℕ, ∀ v : V, (A ^ k) v = 0 → B v ∈ A.maxGenEigenspace 0 := by
    intro k
    induction k with
    | zero =>
        intro v hv0
        have hv' : v = 0 := by
          simpa using hv0
        rw [hv', map_zero]
        exact (A.maxGenEigenspace 0).zero_mem
    | succ k ih =>
        intro v hvk
        have hv' : (A ^ k) (A v) = 0 := by
          rw [← Module.End.mul_apply, ← pow_succ]
          exact hvk
        have hBA : B (A v) ∈ A.maxGenEigenspace 0 := ih (A v) hv'
        have hv_mem : v ∈ A.maxGenEigenspace 0 := (hk v).mpr ⟨k + 1, hvk⟩
        have hcomm := hc v hv_mem
        have hadd : (A * B - B * A) v + B (A v) ∈ A.maxGenEigenspace 0 :=
          Submodule.add_mem _ hcomm hBA
        have hAB : A (B v) ∈ A.maxGenEigenspace 0 := by
          simpa only [LinearMap.sub_apply, Module.End.mul_apply, sub_add_cancel] using hadd
        obtain ⟨j, hj⟩ := (hk (A (B v))).mp hAB
        apply (hk (B v)).mpr
        refine ⟨j + 1, ?_⟩
        rw [pow_succ, Module.End.mul_apply]
        exact hj
  exact aux k v hkA

theorem sl2_step (H E F : End ℂ V) (μ : ℂ)
    (hc : ∀ x : V, E (F x) = F (E x) + H x)
    (v : V) (he : E v = 0)
    (hw : ∀ n : ℕ, H ((F^n) v) = (μ - 2 * (n : ℂ)) • ((F^n) v)) (n : ℕ) :
  E ((F^(n+1)) v) = (((n : ℂ) + 1) * (μ - (n : ℂ))) • ((F^n) v) := by
  induction n with
  | zero =>
      have hbase : E (F v) = μ • v := by
        rw [hc, he, map_zero, zero_add]
        simpa using hw 0
      simpa [hbase]
  | succ n ih =>
      rw [pow_succ' F (n + 1), Module.End.mul_apply, hc, ih, hw (n + 1),
        map_smul, ← Module.End.mul_apply, ← pow_succ' F n, ← add_smul]
      congr 1
      simp only [Nat.cast_succ]
      ring

end BMSZ.Counting.Continuation.AV.StringOperator
