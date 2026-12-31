import CombUnipotent.LeviExtension.PencilLimitSwap
import CombUnipotent.Analysis.IntegralMarkOrbitFrame

/-! # Separate the pencil endpoints by a Boolean family -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T L : End ℂ V} (δ : Bool)

/-- Separate the pencil endpoints by a Boolean family. -/
theorem pencil_limit_separation {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {T L : End ℂ V} (δ : Bool) (h : δ = true → ∀ W : End ℂ V, L - (-L) ≠ ⁅W,T⁆ ∧ -L - L ≠ ⁅W,T⁆) : ∃ (Λ : Type) (_ : Fintype Λ) (A : Λ → End ℂ V), Fintype.card Λ = (if δ then 2 else 1) ∧ (∀ i, A i = L ∨ A i = -L) ∧ ∀ i j, i ≠ j → ∀ Z : End ℂ V, A i - A j ≠ ⁅Z,T⁆ := by
  cases δ with
  | false =>
      refine ⟨Unit, inferInstance, fun _ => L, ?_, ?_, ?_⟩
      · simp
      · intro i
        exact Or.inl rfl
      · intro i j hij
        exact (hij (Subsingleton.elim i j)).elim
  | true =>
      refine ⟨Bool, inferInstance, fun i => if i then L else -L, ?_, ?_, ?_⟩
      · simp
      · intro i
        cases i with
        | false => exact Or.inr rfl
        | true => exact Or.inl rfl
      · exact pencil_limit_swap (h rfl)

end BMSZ.Theory.LeviExtension.Effective
