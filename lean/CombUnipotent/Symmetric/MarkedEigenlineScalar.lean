import CombUnipotent.Symmetric.MarkedWordWeights
import CombUnipotent.Symmetric.MarkedMonomialLie
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # From scalar derivatives to diagonal characters -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked
open BMSZ.Counting.Symmetric.Marked.Cartan BMSZ.Counting.Symmetric.Marked.Frame
attribute [local instance 100] LieRing.ofAssociativeRing

theorem integralWeight_axis_value {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (B : Basis (Fin n) ℂ V) (a : S n) (β : Fin n → ℤ) (i : Fin n) :
    integralWeight B a β (basisAxis B i) = (arrange a β i : ℂ) := by
  exact numberedWeight_axis B a (fun j ↦ (β j : ℂ)) i

theorem ordered_monomial_unique {n : ℕ} (a : S n) (χ : (Fin n → ℂˣ) →* ℂ) (h : RegularAxes χ) :
    ∃! β : Fin n → ℤ, χ = monomial (arrange a β) := by
  obtain ⟨w, hw, hu⟩ := (monomial_unique χ).mp h
  refine ⟨(arrange a).symm w, ?_, ?_⟩
  · change χ = monomial (arrange a ((arrange a).symm w))
    rw [AddEquiv.apply_symm_apply]
    exact hw
  · intro β hβ
    apply (arrange a).injective
    rw [AddEquiv.apply_symm_apply]
    exact hu _ hβ

end BMSZ.Counting.Symmetric.Marked.Cartan
