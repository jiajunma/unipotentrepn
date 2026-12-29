import CombUnipotent.Analysis.NativeBar
import CombUnipotent.Analysis.NativeFirst
import CombUnipotent.Analysis.PositiveWave

/-!
# The opposite full lift and the right radical of (6.8)

Conjugate the ordinary full lift of the conjugate source. The map on
tensors uses pointwise conjugation in the Schrödinger model. It sends
the diagonal relations to the relations for the contragredient action.
This works without an invariant inner product on the source.
-/

noncomputable section
namespace BMSZ.Analysis.Symplectic

open MeasureTheory Heisenberg TensorIdentification CompletedTensor QuotientDual
open SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {l : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

/-- The map from the conjugate realization of the right tensor in (6.8). -/
def oppositeTensor : CompletedTensor (Bar V) (Model l) ≃L⋆[ℂ] CompletedTensor V (Model l) :=
  let f : CompletedTensor (Bar V) (Model l) →L⋆[ℂ] CompletedTensor V (Model l) :=
    conjMap ofBar conjugation
  let u : CompletedTensor V (Model l) →L⋆[ℂ] CompletedTensor (Bar V) (Model l) :=
    conjMap toBar conjugation
  have h₁ : u.comp f = ContinuousLinearMap.id ℂ _ := CompletedTensor.ext _ _ (by
    intro x y
    change conjMap toBar conjugation (conjMap ofBar conjugation (pureTensor x y)) = pureTensor x y
    rw [conjMap_pure, conjMap_pure]
    exact congrArg (pureTensor x) (bar_bar y))
  have h₂ : f.comp u = ContinuousLinearMap.id ℂ _ := CompletedTensor.ext _ _ (by
    intro x y
    change conjMap ofBar conjugation (conjMap toBar conjugation (pureTensor x y)) = pureTensor x y
    rw [conjMap_pure, conjMap_pure]
    exact congrArg (pureTensor x) (bar_bar y))
  ⟨⟨f.toLinearMap, u, DFunLike.congr_fun h₁, DFunLike.congr_fun h₂⟩, f.continuous, u.continuous⟩

theorem opposite_pure (x : V) (u : Model l) :
    oppositeTensor (pureTensor (toBar x) u) = pureTensor x (bar u) :=
  conjMap_pure ofBar conjugation _ _

variable (Ω : Oscillator (G × H) l) (σ : H →* (V →L[ℂ] V))

theorem opposite_source (h : H) (w : CompletedTensor (Bar V) (Model l)) :
    oppositeTensor (CompletedTensor.map (conjugateAction σ h) (source Ω h) w) =
      CompletedTensor.map (σ h) (Ω.atPoint (1,h)).dual (oppositeTensor w) := by
  refine CompletedTensor.induct w (isClosed_eq
    (oppositeTensor.continuous.comp (CompletedTensor.map (conjugateAction σ h) (source Ω h)).continuous)
    ((CompletedTensor.map (σ h) (Ω.atPoint (1,h)).dual).continuous.comp oppositeTensor.continuous))
    ?_ ?_
  · intro x y
    simp only [Function.comp_apply, CompletedTensor.map_pure]
    change oppositeTensor (pureTensor (toBar (σ h (ofBar x))) (source Ω h y)) =
      CompletedTensor.map (σ h) (Ω.atPoint (1,h)).dual (oppositeTensor (pureTensor (toBar (ofBar x)) y))
    rw [opposite_pure, opposite_pure, CompletedTensor.map_pure]
    change _ = pureTensor _ (bar ((Ω.atPoint (1,h)).op (bar (bar y))))
    rw [bar_bar]
    rfl
  intro x y hx hy
  simp only [Function.comp_apply] at hx hy ⊢
  rw [map_add, map_add, map_add, map_add, hx, hy]

theorem opposite_target (g : G) (w : CompletedTensor (Bar V) (Model l)) :
    oppositeTensor ((target Ω).onTensor (Bar V) g w) =
      CompletedTensor.map (ContinuousLinearMap.id ℂ V) ((target Ω).dual g) (oppositeTensor w) :=
  conjMap_intertwine ofBar conjugation _ _ (Ω.bar_target g) w

end BMSZ.Analysis.Symplectic
