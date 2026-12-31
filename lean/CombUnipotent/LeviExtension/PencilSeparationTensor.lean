import CombUnipotent.LeviExtension.PencilTangentEntry

/-! # Equal tensor parameters give common readings of the two witnesses -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {V Λ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : End ℂ V) (A : Λ → End ℂ V)
    (u : MvPowerSeries Unit ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ)
    (D : Λ → MvPowerSeries Unit ℂ ⊗[ℂ] End ℂ V)

/-- Equal tensor parameters give common readings of the two witnesses. -/
theorem pencil_separation_tensor {V Λ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T : End ℂ V) (A : Λ → End ℂ V) (u : MvPowerSeries Unit ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ) (D : Λ → MvPowerSeries Unit ℂ ⊗[ℂ] End ℂ V) (ht : ∀ i, ∃ X : End ℂ V, ∀ l : Dual ℂ (End ℂ V), (u (read l (D i))).snd = l (⁅X,T⁆ + A i)) (i : Λ) (j : Λ) (h : D i = D j) : ∃ X Y : End ℂ V, ∀ l : Dual ℂ (End ℂ V), l (⁅X,T⁆ + A i) = l (⁅Y,T⁆ + A j) := by
  obtain ⟨X, hX⟩ := ht i
  obtain ⟨Y, hY⟩ := ht j
  refine ⟨X, Y, ?_⟩
  intro l
  calc
    l (⁅X,T⁆ + A i) = (u (read l (D i))).snd := (hX l).symm
    _ = (u (read l (D j))).snd := by rw [h]
    _ = l (⁅Y,T⁆ + A j) := hY l

end BMSZ.Theory.LeviExtension.Effective
