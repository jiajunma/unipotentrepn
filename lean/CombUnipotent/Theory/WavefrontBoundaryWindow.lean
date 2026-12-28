import CombUnipotent.Theory.WavefrontBoundaryParam

/-! # Restricting an exponential chart to a matrix neighborhood -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable {z : RealClasses C zs} (p : KKSChart z) {U B : Set (Chart V)}
    {f : Chart V → Chart V} {c : ℝ≥0∞}

def KKSChart.window (p : KKSChart z) (U : Set (Chart V)) : Set (ModelSpace p.dim) :=
  p.domain ∩ p.coord ⁻¹' U

theorem KKSChart.open_window (hu : IsOpen U) : IsOpen (p.window U) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact inter_mem (p.open_domain.mem_nhds hx.1)
    ((p.density x hx.1).1.continuousAt.preimage_mem_nhds (hu.mem_nhds hx.2))

theorem KKSChart.window_measurable (hb : MeasurableSet B) :
    MeasurableSet (p.window B) :=
  p.open_domain.measurableSet.inter (p.measurable hb)

theorem KKSChart.window_mono (hb : B ⊆ U) : p.window B ⊆ p.window U :=
  fun _ hx ↦ ⟨hx.1,hb hx.2⟩

theorem KKSChart.window_image (hb : B ⊆ p.target) :
    p.coord '' p.window B = B ∩ stratum z := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨hy.2,p.image hy.1⟩
  rintro ⟨hx,ho⟩
  obtain ⟨h,e⟩ := p.valid (hb hx) ho
  exact ⟨_,⟨h,show p.coord (p.read x) ∈ B from e.symm ▸ hx⟩,e⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
