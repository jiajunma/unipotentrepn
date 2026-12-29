import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryTensor
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Continuous slices of a completed projective tensor

A functional on the second factor gives a continuous map to the first
factor. The construction uses the tensor unit on a complete space.
Linearity in the functional carries no topological assertion about
joint evaluation on a dual space.
-/

noncomputable section
namespace BMSZ.Howe.Tensor
open Analysis Analysis.CompletedTensor
open Theory.GoodIntegral.OscillatorChoice.Rallis.OrdinaryPair (unit unit_pure)

variable {E F : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [CompleteSpace E] [T2Space E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]

theorem uniform_scalar (E : Type) [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] : UniformContinuousConstSMul ℂ E :=
  ⟨fun c ↦ (c • ContinuousLinearMap.id ℂ E).uniformContinuous⟩

attribute [local instance] uniform_scalar

def contract (L : F →L[ℂ] ℂ) : CompletedTensor E F →L[ℂ] E :=
  (unit E).toContinuousLinearMap.comp ((CompletedTensor.map L
    (ContinuousLinearMap.id ℂ E)).comp CompletedTensor.swap)

theorem contract_pure (L : F →L[ℂ] ℂ) (x : E) (y : F) :
    contract L (pureTensor x y) = L y • x := by
  simp only [contract,ContinuousLinearMap.comp_apply,swap_pure,CompletedTensor.map_pure,
    ContinuousLinearMap.id_apply,ContinuousLinearEquiv.coe_coe,unit_pure]

def slice : (F →L[ℂ] ℂ) →ₗ[ℂ] (CompletedTensor E F →L[ℂ] E) where
  toFun := contract
  map_add' L M := by
    apply CompletedTensor.ext
    intro x y
    rw [contract_pure]
    change (L y + M y) • x = contract L (pureTensor x y) + contract M (pureTensor x y)
    rw [contract_pure,contract_pure,add_smul]
  map_smul' c L := by
    apply CompletedTensor.ext
    intro x y
    rw [contract_pure]
    change (c * L y) • x = c • contract L (pureTensor x y)
    rw [contract_pure,smul_smul]

theorem slice_pure (L : F →L[ℂ] ℂ) (x : E) (y : F) :
    slice L (pureTensor x y) = L y • x := contract_pure L x y

theorem slice_map (A : E →L[ℂ] E) (B : F →L[ℂ] F) (L : F →L[ℂ] ℂ) (z : CompletedTensor E F) :
    slice L (CompletedTensor.map A B z) = A (slice (L.comp B) z) := by
  have h : (slice L).comp (CompletedTensor.map A B) = A.comp (slice (L.comp B)) := by
    apply CompletedTensor.ext
    intro x y
    simp only [ContinuousLinearMap.comp_apply,CompletedTensor.map_pure,slice_pure,map_smul]
  exact DFunLike.congr_fun h z

variable [IsTopologicalAddGroup F] [ContinuousSMul ℂ F] [T2Space F]

theorem finite_map (B : F →L[ℂ] F) (hb : FiniteDimensional ℂ (LinearMap.range B.toLinearMap))
    (z : CompletedTensor E F) (hz : ∀ L : F →L[ℂ] ℂ, slice L z = 0) :
    CompletedTensor.map (ContinuousLinearMap.id ℂ E) B z = 0 := by
  let V := LinearMap.range B.toLinearMap
  let b := Module.finBasis ℂ V
  let C : F →L[ℂ] V := B.rangeRestrict
  let L (i) := ((b.coord i).toContinuousLinearMap).comp C
  have h : CompletedTensor.map (ContinuousLinearMap.id ℂ E) B =
      ∑ i, (fixedRight (E := E) (b i).val).comp (slice (L i)) := by
    apply CompletedTensor.ext
    intro x y
    rw [CompletedTensor.map_pure,ContinuousLinearMap.id_apply,sum_apply]
    change pureTensor x (B y) = _
    have hy : B y = ∑ i, L i y • (b i).val := by
      simpa only [Submodule.subtype_apply,map_sum,map_smul] using!
        (congrArg V.subtype (b.sum_repr (C y))).symm
    rw [hy]
    change CompletedTensor.pure x _ = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (CompletedTensor.pure x) (L i y • (b i).val) = fixedRight (b i).val (slice (L i) (pureTensor x y))
    rw [map_smul,slice_pure,map_smul,fixedRight_apply]
    rfl
  rw [h,sum_apply]
  exact Finset.sum_eq_zero (fun i _ ↦ by rw [ContinuousLinearMap.comp_apply,hz,map_zero])

theorem slice_swap {V : Type} [AddCommGroup V] [Module ℂ V] [UniformSpace V]
    [IsUniformAddGroup V] [CompleteSpace V] [T2Space V] [PolynormableSpace ℂ V]
    (M : E →L[ℂ] ℂ) (L : V →L[ℂ] ℂ) (z : CompletedTensor E V) :
    M (slice L z) = L (slice M (swap z)) := by
  have h : M.comp (slice L) = (L.comp (slice M)).comp swap := by
    apply CompletedTensor.ext
    intro x y
    simp only [ContinuousLinearMap.comp_apply,swap_pure,slice_pure,map_smul,smul_eq_mul]
    exact mul_comm _ _
  exact DFunLike.congr_fun h z

omit [IsTopologicalAddGroup F] [ContinuousSMul ℂ F] [T2Space F] in
theorem swap_map (A : E →L[ℂ] E) (B : F →L[ℂ] F) (z : CompletedTensor E F) :
    swap (CompletedTensor.map A B z) = CompletedTensor.map B A (swap z) := by
  have h : swap.comp (CompletedTensor.map A B) = (CompletedTensor.map B A).comp swap := by
    apply CompletedTensor.ext
    intro x y
    simp only [ContinuousLinearMap.comp_apply,CompletedTensor.map_pure,swap_pure]
  exact DFunLike.congr_fun h z

end BMSZ.Howe.Tensor
