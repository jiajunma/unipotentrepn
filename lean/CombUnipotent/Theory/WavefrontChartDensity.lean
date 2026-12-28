import CombUnipotent.Theory.WavefrontChartEquality

/-! # Deriving local density from the two single-group integration laws -/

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

variable {hp : Isotropic C P} {c : ℝ≥0} (s : Kind)
  (U : realRadical C P ≃L[ℝ] realRadical C P)
  (hU : ∀ z y, 2 * Real.pi * inner ℝ z (U y) = radicalPhase C P z y)
  (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
  (hd : finrank ℂ (middle C P) = ys.sum) (hb : second ys ≤ finrank ℂ P) [NeZero c]
  {M : Orbital hp.adapted.space ys}
  {D : Orbital C (induceComplex s (finrank ℂ P) ys)}
  (hm : OrbitalCoordinates M)
  (hdensity : ∀ z, LiouvilleRule z (D.μ z))

include hU hs hk hd hb hm hdensity

theorem localDensity_of_coordinates (hK : CompactCoordinates C P c) :
    LocalDensity hp (verticalMeasure (compactHaar C) (radicalHaar U c)) M D := by
  intro N T hN hn ht hc Q hq A ha ha' hu
  obtain ⟨W,hW⟩ := patch_window hs hk hd hb hN hn ht hc hK hm hq (ha.mem_nhds ha') hu
  exact ⟨W.target,W.open_target.mem_nhds hW,W.integrals U hU hs hk hd hb hm hdensity ha⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
