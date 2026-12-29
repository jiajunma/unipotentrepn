import CombUnipotent.Howe.TensorSlice
import CombUnipotent.Analysis.OpenCellInductionTensor
import CombUnipotent.Analysis.QuotientDualCategory

/-!
# Joint continuity of contraction against an actual pairing

Extend the continuous pairing to the projective completion of its
two arguments. The tensor associator then reduces joint continuity
to continuity of a single slice.
-/

noncomputable section
namespace BMSZ.Howe.Tensor
open Analysis Analysis.CompletedTensor Analysis.QuotientDual

variable {X U Y : Type}
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y] [IsUniformAddGroup Y]
  [PolynormableSpace ℂ Y] [CompleteSpace Y] [T2Space Y]

def dual (J : Pairing X U) (hc : Continuous fun z : X × U ↦ J z.1 z.2) :
    U →ₗ[ℂ] (X →L[ℂ] ℂ) where
  toFun u := ⟨J.flip u,hc.comp (continuous_id.prodMk continuous_const)⟩
  map_add' u v := ContinuousLinearMap.ext fun x ↦ map_add (J x) u v
  map_smul' c u := ContinuousLinearMap.ext fun x ↦ map_smul (J x) c u

theorem slice_pair (J : Pairing X U) (hc : Continuous fun z : X × U ↦ J z.1 z.2)
    (R : CompletedTensor X U →L[ℂ] ℂ) (h : ∀ x u, R (pureTensor x u) = J x u)
    (u : U) (z : CompletedTensor Y X) :
    slice (dual J hc u) z = slice R (shift (pureTensor z u)) := by
  have he : slice (dual J hc u) = (slice R).comp (shift.comp (fixedRight (E := CompletedTensor Y X) u)) := by
    apply CompletedTensor.ext
    intro y x
    simp only [ContinuousLinearMap.comp_apply,fixedRight_apply,shift_pure,slice_pure,h]
    rfl
  exact DFunLike.congr_fun he z

theorem continuous_contraction [PolynormableSpace ℂ X] [PolynormableSpace ℂ U]
    (J : Pairing X U) (hc : Continuous fun z : X × U ↦ J z.1 z.2) :
    Continuous fun z : U × CompletedTensor Y X ↦ slice (dual J hc z.1) z.2 := by
  obtain ⟨R,h⟩ := OpenCell.Induction.extend J hc
  simp only [slice_pair J hc R h]
  exact (slice R).continuous.comp (shift.continuous.comp (continuous_pureTensor.comp continuous_swap))

end BMSZ.Howe.Tensor
