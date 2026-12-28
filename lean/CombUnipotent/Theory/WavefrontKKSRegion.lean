import CombUnipotent.Theory.WavefrontKKSMeasure

/-! # The entire overlap in exponential coordinates -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable {E : Type} {z : RealClasses C zs} {S : Set E} {φ : E → Chart V}

variable (p : KKSChart z)

theorem KKSChart.valid {y : Chart V} (hy : y ∈ p.target) (ho : y ∈ stratum z) :
    p.read y ∈ p.domain ∧ p.coord (p.read y) = y := by
  have h : y ∈ p.coord '' p.domain := by rw [p.image_eq]; exact ⟨hy,ho⟩
  obtain ⟨x,hx,rfl⟩ := h
  rw [p.left hx]
  exact ⟨hx,rfl⟩

theorem KKSChart.coord_mem {x : ModelSpace p.dim} (hx : x ∈ p.domain) :
    p.coord x ∈ p.target :=
  (show p.coord x ∈ p.target ∩ stratum z from p.image_eq ▸ Set.mem_image_of_mem _ hx).1

theorem KKSChart.overlap_image (ho : Set.MapsTo φ S (stratum z)) :
    (p.read ∘ φ) '' (S ∩ φ ⁻¹' p.target) = p.domain ∩ p.coord ⁻¹' (φ '' S) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨h₁,h₂⟩ := p.valid hx.2 (ho hx.1)
    exact ⟨h₁,x,hx.1,h₂.symm⟩
  rintro ⟨hy,x,hx,e⟩
  have ht := p.coord_mem hy
  rw [← e] at ht
  exact ⟨x,⟨hx,ht⟩,by rw [Function.comp_apply,e,p.left hy]⟩

theorem KKSChart.overlap_inj (hi : Set.InjOn φ S) (ho : Set.MapsTo φ S (stratum z)) :
    Set.InjOn (p.read ∘ φ) (S ∩ φ ⁻¹' p.target) := by
  intro x hx y hy h
  have e := congrArg p.coord h
  exact hi hx.1 hy.1 ((p.valid hx.2 (ho hx.1)).2.symm.trans
    (e.trans (p.valid hy.2 (ho hy.1)).2))

theorem KKSChart.overlap_local [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hs : IsOpen S) (ho : Set.MapsTo φ S (stratum z))
    {x : E} (hx : x ∈ S ∩ φ ⁻¹' p.target) (hd : DifferentiableAt ℝ φ x) :
    φ =ᶠ[𝓝 x] p.coord ∘ (p.read ∘ φ) := by
  filter_upwards [hs.mem_nhds hx.1,
    hd.continuousAt.preimage_mem_nhds (p.open_target.mem_nhds hx.2)] with y hy ht
  exact (p.valid ht (ho hy)).2.symm

end BMSZ.Theory.WavefrontRow.Incidence.Germs
