import CombUnipotent.Analysis.OpenCellCompactProduce

/-! # Compact picture consequences of the Witt model -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Induction Induction.Packing Kernel
variable {G H E F W : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Induction.Model H H F W χ ρ}

variable {U D : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  {S : Type*} [Group S] {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {ι : G →* H} {η : S →* H} {I₀ X₀ : Type*} [TopologicalSpace X₀]
  {Z : Type} [TopologicalSpace H] [TopologicalSpace S]
  [MeasurableSpace S]
  [FiniteDimensional ℝ D] {ds : Measure S}
  {θ : S → ℂ}

variable [MeasurableSpace G] {μ : Measure G} [MeasurableMul G] [μ.IsMulLeftInvariant]
  [SigmaFinite μ] [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W]
  {X Y₀ I : Type*} [TopologicalSpace X] [TopologicalSpace Y₀]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [Group X]
  [FiniteDimensional ℝ U]

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {J₀ : Type*} {q : J₀ → T → H} {κ : X →* H}

variable {L : Type*} [AddCommGroup L] [Module ℂ L] [UniformSpace L]

variable {Z₀ : Type*} [NormedAddCommGroup Z₀] [InnerProductSpace ℝ Z₀]
  [FiniteDimensional ℝ Z₀]

variable {Q₀ : Gram.Parabolic ι η κ} {Y : Gram.Witt Q₀ A B Z₀}
  {K : Picture M X} {pr : H → Y₀} {P : Bundle pr I V}

namespace MatrixData
variable (R : MatrixData K Y ds θ q P L I₀ X₀ Z)
include R

variable {L₁ : Type*} [Group L₁] {i₁ : L₁ →* G} {j₁ : L₁ →* X}
omit [FiniteDimensional ℝ U] [MeasurableSpace G] [MeasurableMul G]
  [T2Space W] [CompleteSpace W] [PolynormableSpace ℂ W] in
theorem levi (h : Stabilizers Y i₁ j₁) : Levi K κ i₁ j₁ := by
  constructor
  · intro k x
    simp only [R.right,R.base,map_mul]
  · intro l
    simp only [R.left,R.base,map_one,map_inv,h.inclusion,inv_mul_cancel]

theorem flagSection {d : Extension μ M} (h : Saturated d P η θ) :
    FlagSection K (flag Y ∘ κ) := by
  have hh := h.flag K (flag Y) (fun i ↦ flag_smooth Y (R.charts.lift i))
    (flag_left Y) (fun g y ↦ by rw [R.left]; exact flag_middle Y g y)
  rwa [funext R.base] at hh

omit [FiniteDimensional ℝ U] [MeasurableSpace G] [MeasurableMul G]
  [T2Space W] [CompleteSpace W] [PolynormableSpace ℂ W] in
theorem equivariant (w : fixed M.δ) (g y) :
    (χ g • ρ g) (M.fib.ev (ι g⁻¹ * y) w.val) = M.fib.ev y w.val := by
  rw [← R.left,← M.fib.action,w.prop]

end MatrixData
end Compact
end BMSZ.Analysis.OpenCell
