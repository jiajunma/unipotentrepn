import CombUnipotent.Theory.WavefrontFourierUniformSlice

/-! # Constructing the diagonal Schwartz function in the descent identity -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical SchwartzMap ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel

variable (hp : Isotropic C P)

variable (dk : Measure C.compactGroup) [IsFiniteMeasure dk]
    (dR : Measure (realRadical C P)) [dR.IsAddHaarMeasure]

theorem slice_integrable (φ : 𝓢(Chart V,ℂ)) (x : Chart V) (hx : Block hp x) :
    Integrable (fun v ↦ φ (act x v)) (verticalMeasure dk dR) := by
  rw [verticalMeasure,integrable_map_equiv]
  exact (slice_uniform hp dk dR φ).value ⟨x,hx⟩

theorem slice_related (φ : 𝓢(Chart V,ℂ)) :
    ∃ ψ : 𝓢(Chart V,ℂ), Related hp (verticalMeasure dk dR) φ ψ := by
  obtain ⟨ψ,hψ⟩ := schwartz_extension (realBlocks hp) (slice_uniform hp dk dR φ).mean
  refine ⟨ψ,fun x hx ↦ ?_⟩
  rw [slice,verticalMeasure,integral_map_equiv]
  exact hψ ⟨x,hx⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
