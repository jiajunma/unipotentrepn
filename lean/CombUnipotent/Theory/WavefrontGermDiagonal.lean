import CombUnipotent.Theory.WavefrontGermCovariance

/-! # The character on the diagonal copy of the middle group -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

set_option maxHeartbeats 1800000 in
theorem diagonal_trivial (ψ : u.frame.native.large →* ℂ)
    (hψ : u.frame.native.Natural ψ) (g : A.G) :
    ψ (diagonalLift u.frame.native.diagonal g) = 1 := by
  let p := u.frame.native
  have a := p.splitCoordinates
  have hY := a.stabilizers p.hflag
  have hor := a.isometry p.space p.form
  have hj := a.middle p.space p.form
  obtain ⟨hc,hm,_⟩ := a.continuous p.space hj p.diagonal p.form hY
  have hdef := (F.d k).defining u.C₀ u.C₃ (F.phase k)
  have ht' := F.diagonal_type u.C₀ u.C₃ p.forms p.space hj p.paper k p.quaternionic
  obtain ⟨ha,hb,hm'⟩ := F.embeddings u.C₀ u.C₂ k p.diagonal (fun _ ↦ u.frame.injective)
  obtain ⟨he,_,_⟩ := hψ.power.restrictions p.forms p.space hor hj p.form p.diagonal a.image
    p.size p.paper ψ hψ.continuous ht' hY hdef ha hb hm' u.C₃.cont hc F.cont hm
  exact DFunLike.congr_fun he g

end BMSZ.Theory.WavefrontRow.Incidence.Germs
