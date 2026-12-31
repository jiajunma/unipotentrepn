import CombUnipotent.Theory.WavefrontReadings
import CombUnipotent.Theory.GoodIntegralSectionFamily

/-! # Geometry at one section action of a registered parabolic -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

open GoodIntegral.Directional
open InductionStep.ClassicalGroup

variable {A : Stage} {UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (D : LocalData) (Z : Weak.Diagrams A.toClassicalGroup UG RG s xs q i)
  (X : Smooth A) (u : Z.family.Coordinates k)

/-- The only cycle input in a chart is the registration of the two
actual filtrations and the corresponding real wavefront cycles. -/
def registered : Evidence UG :=
  fun {_} _ _ _ ρ ↦ {p : Pair Z u X.π ρ // model Z u p ∈ D.parabolics}

abbrev Section (ψ : u.frame.native.large →* ℂ) :=
  GeometryWith Z X k u ψ (registered D Z X u)

variable {D Z X u} {ψ : u.frame.native.large →* ℂ} {L : Sections RG} {Y : Sections UG}

/-- The registered target action is the action in the supplied sections. -/
theorem pair (z : Section D Z X u ψ L Y) :
    ∃ p : Pair Z u X.π Y.τ, model Z u p ∈ D.parabolics := by
  cases z with
  | chart _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w => exact ⟨w.val,w.prop⟩

variable [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)]

set_option maxHeartbeats 1600000 in
theorem geometry (h : Setup s xs q) (z : Section D Z X u ψ L Y) :
    SectionGeometry Z X k u ψ L Y := by
  cases z with
  | chart R R' hpr L₁ L₂ hπ₀ hσ₀ hl hr' hc₁' hc₂' hs₁ hs₂ hT₁ hT₂ hσ hπ w =>
    exact .chart R R' hpr L₁ L₂ hπ₀ hσ₀ hl hr' hc₁' hc₂' hs₁ hs₂ hT₁ hT₂ hσ hπ
      (fun ha ↦ realCycles Z u w.val w.prop ha h)

theorem section_ranks (h : Setup s xs q)
    (hv : A.cycle ∈ MYD.fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (ha : (assignment (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has X.π A.cycle)
    (r : Result X) (z : Section D Z X u ψ L Y) :
    ranked (Z.phase i).target (doubledOrbit s xs (q.1+q.2)) Y.τ (InducedWeak s xs q A.cycle) := by
  obtain ⟨p,hp⟩ := pair z
  exact target_ranked Z u p hp ha r.genuine hv h

end WavefrontRow
end BMSZ.Theory
