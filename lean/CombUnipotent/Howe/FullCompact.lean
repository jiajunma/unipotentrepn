import CombUnipotent.Howe.FullExact

/-!
# Preservation of injections for a compact source

On the averaging sections the lifted map acts as the tensor map
itself. In finite dimension a linear left inverse is continuous.
No choice of an equivariant left inverse is needed.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Symplectic Heisenberg QuotientDual
open scoped Classical
attribute [local instance] Two.model_poly CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient StarExact.full_t2 StarExact.full_smul

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)
  {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (F →L[ℂ] F)}
  (f : E →L[ℂ] F) (hf : ∀ g x, f (π g x) = σ g (f x))

theorem tensorMap_injective [T2Space F] [FiniteDimensional ℂ F]
    [ContinuousSMul ℂ F] [ContinuousSMul ℂ E] (h : Function.Injective f) :
    Function.Injective (P.tensorMap f) := by
  obtain ⟨i,hi⟩ := f.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  let j : F →L[ℂ] E := ⟨i,i.continuous_of_finiteDimensional⟩
  have he : (P.tensorMap j).comp (P.tensorMap f) =
      ContinuousLinearMap.id ℂ (CompletedTensor E (Model P.dim)) := by
    apply CompletedTensor.ext
    intro x y
    rw [ContinuousLinearMap.comp_apply,tensorMap_pure,tensorMap_pure,
      show j (f x) = x from DFunLike.congr_fun hi x];rfl
  exact Function.LeftInverse.injective (g := P.tensorMap j) (fun z ↦ DFunLike.congr_fun he z)

variable [CompactSpace A.G] (a : CasselmanWallach P.source π) (b : CasselmanWallach P.source σ)
include a b

theorem compact_fullMap :
    ∃ (i : LiftSpace P.ω π →L[ℂ] CompletedTensor E (Model P.dim))
      (j : LiftSpace P.ω σ →L[ℂ] CompletedTensor F (Model P.dim)),
      Function.RightInverse i (differences P.ω π).mkQ ∧
      Function.RightInverse j (differences P.ω σ).mkQ ∧
      ∀ z, j (P.fullMap f hf z) = P.tensorMap f (i z) := by
  obtain ⟨i,hi,hri,_⟩ := P.compact_split a A.dg
  obtain ⟨j,hj,hrj,_⟩ := P.compact_split b A.dg
  refine ⟨i,j,hi,hj,fun z ↦ ?_⟩
  have he : ∀ g, P.diagonalSource π g (i z) = i z :=
    show i z ∈ {w | ∀ g, P.diagonalSource π g w = w} by rw [← hri];exact Set.mem_range_self z
  have h : P.tensorMap f (i z) ∈ Set.range j := by
    rw [hrj]
    intro g
    rw [← P.tensorMap_source f hf,he]
  obtain ⟨w,hw⟩ := h
  have hu : P.fullMap f hf z = w := by
    rw [← hi z,fullMap_class,← hw,hj w]
  rw [hu,hw]

theorem compact_fullMap_injective (h : Function.Injective f) :
    Function.Injective (P.fullMap f hf) := by
  have := a.poly
  have := b.poly
  have := b.separated
  have := b.compact_finite
  obtain ⟨i,j,hi,_,he⟩ := P.compact_fullMap f hf a b
  intro z w e
  exact hi.injective (P.tensorMap_injective f h ((he z).symm.trans
    ((congrArg j e).trans (he w))))

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
