import CombUnipotent.LeviExtension.PencilSeparationTensor
import CombUnipotent.LeviExtension.PencilSeparationVector
import CombUnipotent.LeviExtension.PencilTangentEntry

/-! # Separate distinct indices by a linear functional -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {V Λ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : End ℂ V) (A : Λ → End ℂ V)
    (u : MvPowerSeries Unit ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ)
    (D : Λ → MvPowerSeries Unit ℂ ⊗[ℂ] End ℂ V)

/-- Separate distinct indices by a linear functional. -/
theorem pencil_separation_injective
    (hne : ∀ i j, i ≠ j → ∀ Z : End ℂ V, A i - A j ≠ ⁅Z,T⁆)
    (ht : ∀ i, ∃ X : End ℂ V, ∀ l : Dual ℂ (End ℂ V), (u (read l (D i))).snd = l (⁅X,T⁆ + A i)) :
    Function.Injective D := by
  intro i j hD
  classical
  by_contra hij
  obtain ⟨X, hX⟩ := ht i
  obtain ⟨Y, hY⟩ := ht j
  obtain ⟨l, hl⟩ := pencil_separation_vector T (A i) (A j) X Y (hne i j hij)
  have hsnd : (u (read l (D i))).snd = (u (read l (D j))).snd := by
    rw [hD]
  apply hl
  exact (hX l).symm.trans (hsnd.trans (hY l))

end BMSZ.Theory.LeviExtension.Effective
