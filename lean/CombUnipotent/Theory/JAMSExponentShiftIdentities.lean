import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # Shift operators on the formal monomial basis -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Finsupp

theorem basis_ext {α : Type} {V : Type} [AddCommGroup V] [Module ℂ V] {T S : (α →₀ ℂ) →ₗ[ℂ] V}
    (h : ∀ a, T (Finsupp.single a 1) = S (Finsupp.single a 1)) :
    T = S := by
  apply Finsupp.lhom_ext
  first
  | intro a c
    have hc : (Finsupp.single a c : α →₀ ℂ) = c • Finsupp.single a 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hc, map_smul, map_smul, h a]
  | exact h

theorem basis_nonzero {α : Type} (a : α) :
    (Finsupp.single a (1 : ℂ) : α →₀ ℂ) ≠ 0 := by simp

theorem raise_commute {ι : Type} {V : Type} [AddCommGroup V] [Module ℂ V] (e : ι → ι → ℂ)
    (p : (ι → ℂ) → V) (x : ι → Module.End ℂ V) (hx : ∀ i b, x i (p b) = p (b + e i)) (i j : ι)
    (b : ι → ℂ) :
    x i (x j (p b)) = x j (x i (p b)) := by
  rw [hx j b, hx i (b + e j), hx i b, hx j (b + e i)]
  congr 1
  abel

theorem diagonal_product {ι : Type} {V : Type} [AddCommGroup V] [Module ℂ V] (e : ι → ι → ℂ)
    (p : (ι → ℂ) → V) (x d : ι → Module.End ℂ V) (hx : ∀ i b, x i (p b) = p (b + e i))
    (hd : ∀ i (b : ι → ℂ), d i (p b) = b i • p (b - e i)) (i : ι) (b : ι → ℂ) :
    x i (d i (p b)) = b i • p b := by
  rw [hd, map_smul, hx, sub_add_cancel]

end BMSZ.Theory.Paper.JAMS.Minimal
