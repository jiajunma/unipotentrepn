import CombUnipotent.Analysis.OpenCellCompactOrbit

/-! # The scalar formula for the group action in the open orbit -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Induction Induction.Packing Kernel
open scoped NNReal ENNReal
variable {X K G Ω F V : Type*} [TopologicalSpace K] [MeasurableSpace K]
  [CompactSpace K] [OpensMeasurableSpace K] {dk : Measure K} [IsFiniteMeasure dk]
  [MeasurableSpace X] [MeasurableSpace G] [MeasurableSpace Ω]
  {ν : Measure X} {μ : Measure G} [IsFiniteMeasure ν] [SigmaFinite μ]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {l : F →L[ℂ] C(K,ℂ)} {r : V →L[ℂ] C(K,ℂ)}

variable [TopologicalSpace Ω] [BorelSpace Ω] [T2Space Ω]

variable {H : Type*} [Group H] [Group G] [Group X]
  {m : G →* H} {i : X →* H} {χ : G →* ℂ}
  {S : G → Pairing F V} {W : View dk S}

def point (m : G →* H) (i : X →* H) (z : X × G) : H := m z.2 * i z.1
def restrict (m : G →* H) (i : X →* H) (f : F → H → ℂ)
    (x : F) (z : X × G) : ℂ := f x (point m i z)

variable {f : F → H → ℂ} {v : V → H → ℂ}
  {T : G → F → F}

theorem scalar_cell (O : OpenOrbit Ω dk ν μ W.left W.dual (restrict m i f) (restrict m i v))
    (hT : ∀ g x k, W.left (T g x) k = W.ρ g k * W.left x ((W.action g).move k))
    (ht : ∀ g x y, f (T g x) y = χ g * f x (m g⁻¹ * y)) (g x y) :
    S g x y = ∫ k, ∫ h, χ g * f x (m (g⁻¹*h) * i k) * v y (m h * i k) ∂μ ∂ν := by
  obtain ⟨C⟩ := O.chart
  have h := C.integral (T g x) y
  simp only [restrict,point,hT,ht,← mul_assoc (m _) (m _)] at h
  rw [W.formula]
  simp only [map_mul]
  exact h
end Compact
end BMSZ.Analysis.OpenCell
