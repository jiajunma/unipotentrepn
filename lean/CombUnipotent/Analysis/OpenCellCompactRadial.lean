import CombUnipotent.Analysis.OpenCellCompactData

/-! # Theorem 7.5 margin gives both absolute integrals and the test data -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
variable {K G E U F V X Y : Type*}
  [MeasurableSpace G] [TopologicalSpace K] [MeasurableSpace K]
  [CompactSpace K] [OpensMeasurableSpace K]
  {dk : Measure K} {dg : Measure G}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {a : F →L[ℂ] X} {b : V →L[ℂ] Y}
  {A : G → Pairing E U} {S : G → Pairing X Y}
  {r : Seminorm ℂ (CompletedTensor E X)} {s : Seminorm ℂ (CompletedTensor U Y)}
  {c : ℝ}

variable {S₀ : G → Pairing F V}
  {r₀ : Seminorm ℂ (CompletedTensor E F)} {s₀ : Seminorm ℂ (CompletedTensor U V)}
  {c₀ : ℝ} {p : Seminorm ℂ E} {q : Seminorm ℂ U} {u : G → ℝ}

variable {s₀' : Kind} {N M χ μ : ℝ} {n m : ℕ} [SFinite dk]

omit [CompactSpace K] in
theorem Data.of_radial {W : View dk S}
    (D : Radial dg dk s₀' N M χ μ n m u W.ρ)
    (hμ : 2*|χ| - M/2 - s₀'.mult < μ)
    (h : CoeffBound A p q u) (hp : Continuous p) (hq : Continuous q)
    (hu : Measurable u) (hn : ∀ g, 0 ≤ u g)
    (ha : ∀ x y, Measurable fun g ↦ A g x y)
    (hr : Measurable (Function.uncurry W.ρ))
    (hm : Measurable (fun z : G × K ↦ (W.action z.1).move z.2))
    (he : ∀ g x y, S g (a x) (b y) = S₀ g x y) :
    Data dg W A S₀ a b p q u := by
  refine ⟨hp,hq,h,hn,D.integrable hμ hu hn hr,?_,he⟩
  intro x f y v
  have h₀ : Measurable (fun z : G × K ↦ W.ρ z.1 z.2 *
      W.left f ((W.action z.1).move z.2) * W.dual v z.2) :=
    (hr.mul ((W.left f).continuous.measurable.comp hm)).mul
      ((W.dual v).continuous.measurable.comp measurable_snd)
  simp_rw [W.formula]
  exact (ha x y).aestronglyMeasurable.mul
    h₀.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

end Compact
end BMSZ.Analysis.OpenCell
