import CombUnipotent.Analysis.NativeRallisJetInduced
import CombUnipotent.Analysis.NativeRallisCompleteDoubling

/-! # A separating norm on the induced representation of the smaller classical group -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms Analysis.RootDensity
open Analysis.OpenCell.Kernel Analysis.Positive MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {AG UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {Z : Family AG UG RG s xs q} {k : Cases s xs}
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
open Analysis.QuotientDual Analysis.Symplectic Orbit Orbit.MYD
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
variable {π : AG.G →* (E →L[ℂ] E)} {σ : AG.G →* (H →L[ℂ] H)}
    {u : Z.Coordinates k} {ψ : u.frame.native.large →* ℂ} {Y : Sections UG}

omit [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
set_option maxHeartbeats 1200000 in
theorem InducedCharts.norm (hψ : u.frame.native.Natural ψ)
    (w : InducedCharts π σ u ψ Y)
    (p : BMSZ.Howe.Scale.Controlled π) (hp : ∀ x, p.p x = 0 → x = 0) :
    ∃ q : BMSZ.Howe.Scale.Controlled Y.τ, ∀ y, q.p y = 0 → y = 0 := by
  let b := u.frame.native
  have a := b.splitCoordinates
  have hj := a.middle b.space b.form
  have hY := a.stabilizers b.hflag
  obtain ⟨ha,hm,_⟩ := a.continuous b.space hj b.diagonal b.form hY
  have hAB := b.forms.heights b.space hj b.form b.diagonal a.image hY
    u.C₃.cont ha Z.cont continuous_subtypeVal (u.C₂.finite (Z.phase k).target).isCompact
  have ht := (scalar_bounds u hψ).1.1
  let : SecondCountableTopology u.frame.native.W.small :=
    inferInstanceAs (SecondCountableTopology (u.frame.native.W.small : Set UG.G))
  cases w with
  | charts R _ hpr _ _ =>
    have he := Gram.proper_small R.cosets hpr continuous_subtypeVal b.small_ker
    exact InducedEstimate.induced _ b.par b.Y.blocks hAB.1 hAB.2.continuous hm
      continuous_subtypeVal he ht R.left R.right R.base R.equivariance p hp

end BMSZ.Theory.GoodIntegral.Directional
