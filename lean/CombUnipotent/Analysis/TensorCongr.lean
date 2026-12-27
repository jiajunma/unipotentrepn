import CombUnipotent.Analysis.TensorMap

/-! # Transport on both factors of the completed projective tensor product -/

noncomputable section
namespace BMSZ.Analysis.CompletedTensor

variable {E F U V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

def congr (e : E ≃L[ℂ] U) (f : F ≃L[ℂ] V) : CompletedTensor E F ≃L[ℂ] CompletedTensor U V :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (map e.toContinuousLinearMap f.toContinuousLinearMap)
    (map e.symm.toContinuousLinearMap f.symm.toContinuousLinearMap)
    (ext _ _ fun x y ↦ by simp) (ext _ _ fun x y ↦ by simp)

@[simp] theorem congr_pure (e : E ≃L[ℂ] U) (f : F ≃L[ℂ] V) (x y) :
    congr e f (pureTensor x y) = pureTensor (e x) (f y) :=
  map_pure e.toContinuousLinearMap f.toContinuousLinearMap x y

end BMSZ.Analysis.CompletedTensor
