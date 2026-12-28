import CombUnipotent.Theory.GoodIntegralDirections
import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzSource

/-! # Right translation after parabolic averaging from left translation of scalar tests -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional

variable {G S F L : Type*} [Group G] [TopologicalSpace G] [Group S] [MeasurableSpace S]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup L] [Module ℂ L] [UniformSpace L]

/-- Local left translates in the scalar test space, for example ordinary
Schwartz functions, without prescribing an action on the quotient. -/
def Translations (ev : G → L →L[ℂ] ℂ) : Prop :=
  ∀ d : ℝ → G, Direction d → ∀ z : L, ∃ (v : L) (f : ℝ → L),
    (∀ H : L →L[ℂ] ℂ, HasDerivAt (fun t ↦ H (f t)) (H v) 0) ∧
    ∀ᶠ t in 𝓝 0, ∀ g, ev g (f t) = ev ((d t)⁻¹ * g) z

variable {D T J : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup T] [NormedSpace ℝ T] {B : G →* (D →L[ℝ] D)}
  {η : S →* G} {ds : Measure S} {θ : S → ℂ} {p : J → T → G}
  {v : F → G → ℂ} (u : Packing.Source L B η ds θ p v)

theorem averaged (ρ : G →* (F →L[ℂ] F)) (hr : ∀ g y z, v (ρ g z) y = v z (y*g))
    (ht : Translations u.sample) : InfinitesimalAction ρ := by
  intro d hd x
  obtain ⟨z,rfl⟩ := u.onto x
  obtain ⟨w,f,hw,hf⟩ := ht d hd z
  refine ⟨u.map w,fun H ↦ ?_⟩
  apply (hw (H.comp u.map)).congr_of_eventuallyEq
  filter_upwards [hf] with t h
  apply congrArg H
  apply u.separate
  funext y
  change _ = v (u.map (f t)) y
  simp only [hr,u.formula,mul_inv_rev,mul_assoc,h]

end Directional

end BMSZ.Theory.GoodIntegral
