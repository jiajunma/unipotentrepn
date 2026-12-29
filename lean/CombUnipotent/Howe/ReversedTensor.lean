import CombUnipotent.Analysis.PositiveRealTensor

/-!
# Interchange and conjugation of the two factors of a completed tensor product
-/

noncomputable section
namespace BMSZ.Analysis.CompletedTensor

variable {E F U V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  (J : E →L⋆[ℂ] U) (K : F →L⋆[ℂ] V)

def exchange : CompletedTensor E F →L⋆[ℂ] CompletedTensor V U :=
  swap.comp (conjMap J K)

theorem exchange_pure (x : E) (y : F) :
    exchange J K (pureTensor x y) = pureTensor (K y) (J x) := by
  rw [exchange,ContinuousLinearMap.comp_apply,conjMap_pure,swap_pure]

theorem exchange_left {J' : U →L⋆[ℂ] E} {K' : V →L⋆[ℂ] F}
    (hj : ∀ x, J' (J x) = x) (hk : ∀ y, K' (K y) = y) :
    Function.LeftInverse (exchange K' J') (exchange J K) := by
  have h : (exchange K' J').comp (exchange J K) = ContinuousLinearMap.id ℂ _ := by
    apply CompletedTensor.ext
    intro x y
    rw [ContinuousLinearMap.comp_apply,exchange_pure,exchange_pure,hj,hk]
    rfl
  exact DFunLike.congr_fun h

theorem exchange_map {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    {C : U →L[ℂ] U} {D : V →L[ℂ] V} (h : ∀ x, J (A x) = C (J x))
    (k : ∀ y, K (B y) = D (K y)) (z : CompletedTensor E F) :
    exchange J K (map A B z) = map D C (exchange J K z) := by
  refine induct z (isClosed_eq
    ((exchange J K).continuous.comp (map A B).continuous)
    ((map D C).continuous.comp (exchange J K).continuous)) ?_ ?_
  · intro x y
    simp only [Function.comp_apply,map_pure,exchange_pure,h,k]
  · intro x y hx hy
    simp only [Function.comp_apply] at hx hy ⊢
    rw [map_add,map_add,map_add,map_add,hx,hy]

end BMSZ.Analysis.CompletedTensor
