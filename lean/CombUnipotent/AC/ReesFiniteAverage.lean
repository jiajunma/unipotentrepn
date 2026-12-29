import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-! # Algebraic vector averages against a linear functional
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {G X : Type} [AddCommGroup X] [Module ℂ X]

theorem finite_average (R : Dual ℂ (G → ℂ))
    (f : G → X)
    (h : ∃ n : ℕ, ∃ e : Fin n → X, ∃ L : Fin n → Dual ℂ X, ∀ g, f g = ∑ i, L i (f g) • e i) :
  ∃ x : X, ∀ l : Dual ℂ X, l x = R (fun g ↦ l (f g)) := by
  obtain ⟨n, e, L, he⟩ := h
  refine ⟨∑ i, R (fun g ↦ L i (f g)) • e i, ?_⟩
  intro l
  have hl : (fun g ↦ l (f g)) =
      ∑ i, l (e i) • (fun g ↦ L i (f g)) := by
    funext g
    rw [Finset.sum_apply]
    refine (congrArg l (he g)).trans ?_
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [hl, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

end BMSZ.AC.Rees
