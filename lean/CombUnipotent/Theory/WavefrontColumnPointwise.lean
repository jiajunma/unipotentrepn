import CombUnipotent.Theory.WavefrontColumnSampling
import CombUnipotent.Theory.WavefrontColumnProfiles

/-! # Interpolation of finite-dimensional translation spaces -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

variable {K I : Type} [TopologicalSpace K]

structure Samples (F : I → K → ℂ) where
  J : Type
  [finite : Fintype J]
  s : J → K
  b : J → K → ℂ
  cont : ∀ j, Continuous (b j)
  reconstruct : ∀ i k, F i k = ∑ j, b j k * F i (s j)

attribute [instance] Samples.finite

theorem FiniteProfiles.samples {F : I → K → ℂ} (h : FiniteProfiles F) :
    Nonempty (Samples F) := by
  obtain ⟨V,hV,hc,hv⟩ := h
  let L (k : K) : (K → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj k
  obtain ⟨J,t,s,b,hb,e⟩ := interpolate L (fun _ h ↦ funext h) V
  refine ⟨⟨J,s,b,fun j ↦ hc _ (hb j),?_⟩⟩
  intro i k
  have he := congrFun (e _ (hv i)) k
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm,L,LinearMap.proj_apply] using he

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
