import CombUnipotent.Analysis.OpenCellCompactConjugateOrder

/-! # Passing from arbitrary compact-picture tests to the three types of directions -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace MatrixAdjoint
open OneParam
variable {K H : Type*} [Group K] [TopologicalSpace K] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup K] [IsTopologicalGroup H]
  {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {P : Set (ℝ → K)} {Y : Set (ℝ → H)}
  {u : E → H} {T : H →* (W →L[ℝ] W)} {i : K →* H}
open Derivative Closure
variable {F : Type*} [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  [IsUniformAddGroup F] [PolynormableSpace ℂ F] [T2Space F] [FirstCountableTopology F]
  [CompleteSpace F] {ρ : H →* (F →L[ℂ] F)}


variable [T1Space H]

theorem expand (V : Submodule ℝ (W →L[ℝ] W))
    (hT : Continuous T) (hk : {h | T h = 1}.Finite)
    (hr : ∀ᶠ h in 𝓝 (1:H), Cayley.read (T h) ∈ V)
    (h : Realized (E := ↥V) T Y V.subtypeL) (hw : WeakOn ρ Y)
    {n : ℕ} {A : F →L[ℂ] F} (ha : Order (generators ρ {d | Direction d}) n A) :
    Order (generators ρ Y) n A := by
  obtain ⟨u,hu,hd⟩ := h
  obtain ⟨S⟩ := Cayley.frame V T u hT (Cayley.local_inj hk) hr hd
  have := FiniteDimensional.completeSpace ℝ ↥V
  induction ha with
  | id n => exact .id n
  | add _ _ ih ig => exact .add ih ig
  | smul c _ ih => exact .smul c ih
  | @step n A B hA _ ih => exact (order_generator hT hu S hw A hA).compose ih

end MatrixAdjoint

end Compact
end BMSZ.Analysis.OpenCell
