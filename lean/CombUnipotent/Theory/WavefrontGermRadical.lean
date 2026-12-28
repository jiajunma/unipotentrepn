import CombUnipotent.Theory.WavefrontGermModulus

/-! # Triviality of the normalized scalar on the real unipotent radical -/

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

def normalizedScalar (ψ : u.frame.native.large →* ℂ) : u.frame.native.W.small →* ℂ where
  toFun := smallCharacter u ψ
  map_one' := by simp [smallCharacter,targetScalar]
  map_mul' x y := by
    simp only [smallCharacter,targetScalar,map_mul,NNReal.coe_mul,Real.sqrt_mul
      (NNReal.coe_nonneg _),Complex.ofReal_mul]
    ring

set_option maxHeartbeats 1500000 in
theorem radical_scalar (ψ : u.frame.native.large →* ℂ) (n : u.frame.native.par.N) :
    ∃ t : u.frame.native.W.small, t.val = n.val ∧ smallCharacter u ψ t = 1 := by
  let p := u.frame.native
  have a := p.splitCoordinates
  have hY := a.stabilizers p.hflag
  have hk := lift_central_kernel (Y := p.Y) p.central
  obtain ⟨t,he,hχ⟩ := p.forms.radical_lift p.space p.form p.size p.diagonal hY hk
    (a.image.full p.diagonal) p.radical n.val n.prop
  exact ⟨t,he,hχ (normalizedScalar u ψ)⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
