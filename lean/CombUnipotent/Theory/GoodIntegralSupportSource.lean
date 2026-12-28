import CombUnipotent.Theory.GoodIntegralSupportRapid

/-! # The scalar source from the full Schwartz model and matrix charts -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Filter Topology Metric BoundedContinuousFunction
open scoped Classical ContDiff

namespace Directional.Schwartz

variable {X P G V A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace P] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {B : G →* A} {u : V → G} {w a : X → P → G}
open MeasureTheory
variable {J T L D F S : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] {q : J → T → G}
  [AddCommGroup L] [Module ℂ L] [UniformSpace L]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  [Group S] [MeasurableSpace S] {ds : Measure S} {θ : S → ℂ}
  {M : G →* (D →L[ℝ] D)} {η : S →* G} {v : F → G → ℂ} {e : G → L →L[ℂ] ℂ}

/-- Local coverage of each translated word by the chosen test charts. -/
def Covers (q : J → T → G) (u : V → G) : Prop :=
  ∀ y x, ∃ j z, ContDiffAt ℝ ∞ z x ∧ ∀ᶠ t in 𝓝 x, q j (z t) = y * u t

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompleteSpace V] in
theorem covers_translates (u : V → G) : Covers (fun y x ↦ y * u x) u :=
  fun y _ ↦ ⟨y,id,contDiffAt_id,Eventually.of_forall fun _ ↦ rfl⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompleteSpace V] in
theorem Covers.smooth (hq : Covers q u) {f : G → ℂ}
    (hf : ∀ j, ContDiff ℝ ∞ (fun x ↦ f ((q j x)⁻¹))) (y : G) :
    ContDiff ℝ ∞ (fun x ↦ f ((y * u x)⁻¹)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨j,z,hz,he⟩ := hq y x
  apply ((hf j).contDiffAt.comp x hz).congr_of_eventuallyEq
  filter_upwards [he] with t ht
  simp only [Function.comp_apply,ht]

/-- The realization map and pointwise formula can be supplied by any quotient. -/
def Full.source (h : Full (size M) e) (hp : IsProperMap (graph M))
    (hu : Extension.Product {d | Direction d} u)
    (c : Extension.MatrixFrame B u) (hc : Continuous B) (hq : Covers q u)
    (Z : L →L[ℂ] F) (hz : Function.Surjective Z)
    (hv : ∀ a y, v (Z a) y = ∫ s, θ s * e (y⁻¹ * η s) a ∂ds)
    (hi : Function.Injective v) : Packing.Source L M η ds θ q v where
  sample := e
  continuous a := (h.rapid a).continuous
  decay a := (h.rapid a).decays
  compact _ hf hd := h.compact hu c hc (size_continuous hp) hf (hq.smooth hd)
  map := Z
  onto := hz
  formula := hv
  separate := hi

end Directional.Schwartz

end BMSZ.Theory.GoodIntegral
