import CombUnipotent.CountingProof.CartanFlip
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Determinant

/-! # Exchange a prescribed pair in a symmetric or alternating frame

Rescale the new second vector in the alternating case. The effect on
the diagonal list is independent of the form and the residual line.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open scoped Classical

variable {n d : ℕ} {ε : ℂ}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem exchange_pair (k : Fin n) (he : ε * ε = 1)
    (B : LinearMap.BilinForm ℂ V) (H : Module.End ℂ V)
    (a b : Basis (Paired n d) ℂ V) (x : Fin n → ℤ)
    (hg : ∀ i j, B (b i) (b j) = standardGram ε i j)
    (hb : ∀ i, H (b i) = (pairedWeight (flipWeight k x) i : ℂ) • b i) :
    ∃ c : Basis (Paired n d) ℂ V,
      (∀ i j, B (c i) (c j) = standardGram ε i j) ∧
      (∀ i, H (c i) = (pairedWeight x i : ℂ) • c i) ∧
      (ε = 1 → a.det c = -a.det b) := by
  let p : Paired n d := .inl (.inl k)
  let q : Paired n d := .inl (.inr k)
  let s := Equiv.swap p q
  let m : Paired n d → ℂ := fun i ↦ if i = q then ε else 1
  have hm (i) : IsUnit (m i) := by
    have hn : ε ≠ 0 := by intro h; simp [h] at he
    by_cases h : i = q <;> simp [m, isUnit_iff_ne_zero, hn, h]
  let c := (b.reindex s.symm).isUnitSMul hm
  have hc (i) : c i = m i • b (s i) := by
    unfold c
    rw [Basis.isUnitSMul_apply, Basis.reindex_apply, Equiv.symm_symm]
  have hs (i) : partner (s i) = s (partner i) := by
    rcases i with ((i|i)|i)
    · by_cases h : i = k <;> simp [s, p, q, Equiv.swap_apply_def, partner, h]
    · by_cases h : i = k <;> simp [s, p, q, Equiv.swap_apply_def, partner, h]
    · simp [s, p, q, Equiv.swap_apply_def, partner]
  have ht (i) : m i * (m (partner i) * coefficient ε (s i)) = coefficient ε i := by
    rcases i with ((i|i)|i)
    · by_cases h : i = k <;>
        simp [s, p, q, m, Equiv.swap_apply_def, partner, coefficient, h, he]
    · by_cases h : i = k <;>
        simp [s, p, q, m, Equiv.swap_apply_def, partner, coefficient, h, he]
    · simp [s, p, q, m, Equiv.swap_apply_def, partner, coefficient]
  have hw (i) : pairedWeight (flipWeight k x) (s i) = pairedWeight x i := by
    rcases i with ((i|i)|i)
    · by_cases h : i = k <;>
        simp [s, p, q, Equiv.swap_apply_def, pairedWeight, flipWeight, h]
    · by_cases h : i = k <;>
        simp [s, p, q, Equiv.swap_apply_def, pairedWeight, flipWeight, h]
    · simp [s, p, q, Equiv.swap_apply_def, pairedWeight]
  refine ⟨c, ?_, ?_, ?_⟩
  · intro i j
    rw [hc, hc, map_smul B, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, hg]
    simp only [standardGram, hs, s.injective.eq_iff]
    by_cases h : partner i = j
    · subst j
      simp only [ite_true, ht]
    · simp [h]
  · intro i
    rw [hc, map_smul, hb, hw, smul_comm]
  · intro h
    have eq : ⇑c = ⇑b ∘ Equiv.swap p q := by
      funext i
      rw [hc]
      simp [m, h, s]
    rw [eq]
    exact AlternatingMap.map_swap _ _ (by simp [p,q])

end BMSZ.Counting.DualGroup
