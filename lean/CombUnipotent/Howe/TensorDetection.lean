import CombUnipotent.Howe.TensorSlice
import CombUnipotent.Howe.Average
import CombUnipotent.Analysis.OpenCellGeometryKernels
import CombUnipotent.Analysis.OpenCellClosureTensorConvergence
import CombUnipotent.Analysis.OpenCellFrechetSpace
import CombUnipotent.Analysis.TensorQuotientSpace

/-!
# Separation by one-factor slices on the completed tensor

First convolve the right action with a compact coefficient. Admissibility
makes the resulting operator on the factor finite rank. On the tensor
completion its average agrees with the tensor of that operator by
density. Stone--Weierstrass applied to each scalar orbit recovers the
original tensor from these averages.
-/

noncomputable section
namespace BMSZ.Howe.Tensor
open Analysis Analysis.CompletedTensor Analysis.QuotientDual
open Analysis.OpenCell Analysis.OpenCell.Frechet Analysis.OpenCell.Closure
open MeasureTheory

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable

variable {E F : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E] [T2Space E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [PolynormableSpace ℂ F] [FirstCountableTopology F] [CompleteSpace F] [T2Space F]
  {K : Type} [Group K] [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  [OpensMeasurableSpace K] [SecondCountableTopology K] (dk : Measure K) [IsFiniteMeasure dk]

theorem right_average {T : K → F →L[ℂ] F} (ht : ∀ y, Continuous fun k ↦ T k y)
    {κ : K → ℂ} (hc : Continuous κ) {B : F →L[ℂ] F}
    (hb : ∀ y, Represents dk (fun k ↦ κ k • T k y) (B y))
    (z : CompletedTensor E F) :
    Represents dk (fun k ↦ κ k • right E (T k) z) (right E B z) := by
  obtain ⟨A,ha⟩ := compact_average dk (T := fun k ↦ right E (T k)) hc (right_continuous ht)
  have he : A = right E B := by
    apply CompletedTensor.ext
    intro x y
    apply (ha _).unique
    have h := (hb y).map (fixedLeft x)
    simpa only [Function.comp_def,map_smul,fixedLeft_apply,right_pure] using h
  rw [← he]
  exact ha _

variable [dk.IsOpenPosMeasure] {H : Type} [Group H]

theorem detect (hs : (Kernels.algebra (K := K)).SeparatesPoints)
    {i : K →* H} {π : H →* (F →L[ℂ] F)}
    (ht : ∀ y, Continuous fun k ↦ π (i k)⁻¹ y) (h : Admissible dk i π)
    (z : CompletedTensor E F) (hz : ∀ L : F →L[ℂ] ℂ, slice L z = 0) : z = 0 := by
  have := Analysis.SectionTen.Moment.separating (X := CompletedTensor E F)
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  rw [map_zero]
  let T (k : K) := π (i k)⁻¹
  have hc : Continuous fun k ↦ L (right E (T k) z) := L.continuous.comp (right_continuous ht z)
  have he := Kernels.detect (dk := dk) hs hc (fun κ hk hf ↦ by
    obtain ⟨B,hf',hb⟩ := compact_average_finite dk hk hf ht h
    have ht' := (right_average dk (T := T) ht hk hb z L).2
    have hz' : right E B z = 0 := finite_map B hf' z hz
    rw [hz',map_zero] at ht'
    simpa only [map_smul,smul_eq_mul] using ht'.symm) 1
  have h1 : T 1 = ContinuousLinearMap.id ℂ F := by
    dsimp [T]
    rw [map_one,inv_one,map_one]
    rfl
  have hr : right E (T 1) = ContinuousLinearMap.id ℂ _ := by
    rw [h1]
    exact CompletedTensor.map_id
  rw [hr] at he
  exact he

end BMSZ.Howe.Tensor
