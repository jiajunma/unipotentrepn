import CombUnipotent.Howe.TensorDetection
import CombUnipotent.Howe.RankOneImage

/-!
# Operations on the second factor preserving the actual image

The subspace below need not be closed. To justify invariance under
a compact average we average a preimage in the complete domain and
compare the two vector integrals.
-/

noncomputable section
namespace BMSZ.Howe.Tensor
open Analysis Analysis.CompletedTensor Analysis.OpenCell.Closure Analysis.OpenCell.Frechet
open MeasureTheory

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable

variable {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F]

def preserving (D : Submodule ℂ (CompletedTensor E F)) : Set (F →L[ℂ] F) :=
  {T | ∀ z ∈ D, right E T z ∈ D}

theorem preserving_comp {D : Submodule ℂ (CompletedTensor E F)}
    {R T : F →L[ℂ] F} (hr : R ∈ preserving D) (ht : T ∈ preserving D) :
    R.comp T ∈ preserving D := by
  intro z hz
  have he : right E (R.comp T) = (right E R).comp (right E T) :=
    CompletedTensor.map_comp (ContinuousLinearMap.id ℂ E) R (ContinuousLinearMap.id ℂ E) T
  rw [he]
  exact hr _ (ht z hz)

theorem preserving_sub [ContinuousSMul ℂ F] [IsUniformAddGroup F]
    {D : Submodule ℂ (CompletedTensor E F)} {R T : F →L[ℂ] F}
    (hr : R ∈ preserving D) (ht : T ∈ preserving D) (c : ℂ) :
    R - c • T ∈ preserving D := by
  intro z hz
  have he : right E (R - c • T) = right E R - c • right E T := by
    apply CompletedTensor.ext
    intro x y
    change right E (R - c • T) (pureTensor x y) =
      right E R (pureTensor x y) - c • right E T (pureTensor x y)
    rw [right_pure,right_pure,right_pure]
    change CompletedTensor.pure x (R y - c • T y) =
      CompletedTensor.pure x (R y) - c • CompletedTensor.pure x (T y)
    rw [map_sub,map_smul]
  rw [he]
  exact D.sub_mem (hr z hz) (D.smul_mem c (ht z hz))

section Average
variable {Y W K : Type} [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y]
  [IsUniformAddGroup Y] [PolynormableSpace ℂ Y] [T2Space Y]
  [FirstCountableTopology Y] [CompleteSpace Y]
  [IsUniformAddGroup F] [PolynormableSpace ℂ F] [T2Space F]
  [FirstCountableTopology F] [CompleteSpace F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [PolynormableSpace ℂ W] [FirstCountableTopology W] [CompleteSpace W] [T2Space W]
  [Group K] [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  [OpensMeasurableSpace K] [SecondCountableTopology K] (dk : Measure K) [IsFiniteMeasure dk]

theorem preserving_average (f : W →L[ℂ] CompletedTensor Y F)
    (r : K → W →L[ℂ] W) (t : K → F →L[ℂ] F)
    (hr : ∀ x, Continuous fun k ↦ r k x) (ht : ∀ x, Continuous fun k ↦ t k x)
    (h : ∀ k x, f (r k x) = right Y (t k) (f x))
    {κ : K → ℂ} (hc : Continuous κ) {B : F →L[ℂ] F}
    (hb : ∀ y, Represents dk (fun k ↦ κ k • t k y) (B y)) :
    B ∈ preserving (LinearMap.range f.toLinearMap) := by
  obtain ⟨A,ha⟩ := compact_average dk (T := r) hc hr
  rintro _ ⟨x,rfl⟩
  refine ⟨A x,?_⟩
  change f (A x) = right Y B (f x)
  apply ((ha x).map f).unique
  simpa only [Function.comp_def,map_smul,h] using right_average dk ht hc hb (f x)

end Average

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y]
  [IsUniformAddGroup Y] [PolynormableSpace ℂ Y] [T2Space Y] [CompleteSpace Y]

theorem right_rank_one (T : F →L[ℂ] F) (L : F →L[ℂ] ℂ) (x : F)
    (he : ∀ v, T v = L v • x) (z : CompletedTensor Y F) :
    right Y T z = pureTensor (slice L z) x := by
  have h : right Y T = (fixedRight x).comp (slice L) := by
    apply CompletedTensor.ext
    intro y v
    rw [right_pure,he,ContinuousLinearMap.comp_apply,slice_pure,map_smul,fixedRight_apply]
    exact map_smul (CompletedTensor.pure y) (L v) x
  rw [h]
  rfl

end BMSZ.Howe.Tensor
