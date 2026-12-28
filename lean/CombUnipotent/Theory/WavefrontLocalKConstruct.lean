import CombUnipotent.Theory.WavefrontLocalKSection

/-! # The actual compact domain at an arbitrary real isotropic plane -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

variable {hp : Isotropic C P} {k : realRadical C P → C.compactGroup}
  (r : FlagReading hp k)

theorem FlagReading.continuous_jacobian
    (hg : ContDiff ℝ 1 (fun t ↦ compactMatrix (k t))) :
    ContinuousOn (fun x ↦ (sectionVelocity hp hg x).jacobian) r.domain :=
  (projectedDet_continuous hp hg).abs.continuousOn.congr
    (fun x hx ↦ sectionVelocity_jacobian hp hg x (r.regular x hx))

def FlagReading.toDomain
    (hg : ContDiff ℝ 1 (fun t ↦ compactMatrix (k t))) (h₀ : k 0 = 1) : CompactDomain C P where
  region := r.region Set.univ
  open_region := r.open_region _ isOpen_univ
  domain := r.domain
  open_domain := r.open_domain
  rep := k
  measurable := (compactPath_continuous hg).measurable
  velocity := sectionVelocity hp hg
  differential z hz := sectionVelocity_at hp hg z (r.regular z hz)
  measurable_jacobian := sectionVelocity_measurable hp hg
  flag := r.flag
  injective := r.injective
  cover := r.cover
  local_section := r.section_continuous (compactPath_continuous hg)
  zero_mem := r.zero_mem
  rep_zero := h₀
  smooth := hg
  continuous_jacobian := r.continuous_jacobian hg
  parameter := r.parameter
  transition g h := by
    obtain ⟨z,hz,he⟩ := r.cover g h
    exact r.transition g hz he

theorem compact_domain (hp : Isotropic C P) : Nonempty (CompactDomain C P) := by
  obtain ⟨k,h₀,hg,hd⟩ := compact_plane_path C P
  obtain ⟨R⟩ := flag_reading hp hg h₀ hd
  exact ⟨R.toDomain hg h₀⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
