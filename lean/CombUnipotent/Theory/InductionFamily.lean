import CombUnipotent.Theory.InductionSections
import CombUnipotent.Theory.InductionCycleDomain

/-! # Test the registered parabolic family without assuming support, central character or the deck action on its output -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open _root_.ILS FinalTwist MeasureTheory
open Analysis.StarExact Analysis.QuotientDual Topology

variable {D : LocalData} [hNormalizedCenter : Fact (LocalData.NormalizedCenterOn D)]
  [hInducedSupport : Fact (LocalData.InducedSupportOn D)] {xs : DualPart} {s : Kind}
  {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}

/-- The parabolic and all smooth inductions on it. The linear factor
has its actual partition and field, from the same bad-parity model. -/
structure ParabolicFamily (D : LocalData) (C : Charts T)
    (h : DualOrbit xs (root s)) (z : Signs) (L : A.Linear) where
  bad : BadModel D h L
  linear : GLUnitary.Family L
  registered : linear ∈ D.linearFamilies L
  S : Stage
  rows : S.rows = xs
  pos : Position C S s z
  block : pos.SmoothBlock
  cover : S.toClassicalGroup.CoverData
  cycles : S.cycles = Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds.assignment
    cover block.tests.orbit
  P : Submodule ℂ S.V
  iso : Isotropic S.space P
  dim : Module.finrank ℂ P = L.rows.sum
  ind : L.model.U × C.Residual xs s z → T.A
  cw : ∀ a, ind a ∈ T.cw s z
  sections : ∀ a, SectionInduction C S z (reduced xs s z) linear a.1 a.2.val (ind a) pos

namespace ParabolicFamily
variable (b : ParabolicFamily D C h z L)

def ambient : AmbientInduction D C h z L where
  bad := b.bad
  linear := b.linear
  registered := b.registered
  stage := b.S
  rows := b.rows
  pos := b.pos
  block := b.block
  ind := b.ind
  cw := b.cw
  normalized a := (b.sections a).realize.1

def frame (a : L.model.U × C.Residual xs s z) : InductionFrame b.S where
  tests := b.block.tests
  X := (b.block.reg _ (b.cw a)).smooth
  P := b.P
  iso := b.iso
  linear := L.rows
  smaller := goodBV xs s
  νb := Center.point (L.rows.flatMap Neutral.spectrum)
  νg := Center.point (Neutral.values (good xs s))

def Registered : Prop := ∀ a, b.frame a ∈ D.inductionFrames b.S

theorem size (S : Stage) : Form S.rows S.sig.kind S.signs := by
  refine ⟨?_,S.row⟩
  change S.sig.dim = _
  have h := S.dimension
  have neg (hn : (S.sig.dim : ℝ) = S.rows.sum + (-1 : ℝ)) :
      S.sig.dim = S.rows.sum - 1 := by
    have h' : S.sig.dim + 1 = S.rows.sum := by
      have hw : (S.sig.dim : ℝ) + 1 = S.rows.sum := by linarith
      exact_mod_cast hw
    omega
  cases e : S.sig.kind <;> simp only [e,root,orbitDim,Kind.shift,add_zero] at h ⊢ <;>
    first | exact_mod_cast h | exact neg h

omit hNormalizedCenter hInducedSupport in
include b in
theorem valid : Form xs s z := by
  have h := size b.S
  rwa [b.rows,b.pos.kind,b.pos.sign] at h

omit hNormalizedCenter hInducedSupport in
include b in
theorem fits : Fits xs s z := by
  have hsig : b.S.space.gradingSignature = z := b.S.native.matched.signature.trans b.pos.sign
  have he := b.iso.bounds
  rw [b.dim,b.bad.rows,hsig] at he
  exact he

omit hInducedSupport in
theorem center (d : b.Registered) : b.ambient.LeviCharacter := by
  intro a
  have H := hNormalizedCenter.out _ (d a)
  change Infinitesimal (b.block.reg _ (b.cw a)).d b.S.center.incl
    (b.S.center.eval (Center.point (L.rows.flatMap Neutral.spectrum) ++
      Center.point (Neutral.values (good xs s)))) at H
  rw [b.bad.rows] at H
  exact H

omit hNormalizedCenter hInducedSupport in
theorem residual : b.iso.adapted.space.gradingSignature = reduced xs s z := by
  have hsig : b.S.space.gradingSignature = z := b.S.native.matched.signature.trans b.pos.sign
  rw [b.iso.signature,b.dim,b.bad.rows] at hsig
  refine Eq.trans ?_ (congrArg (reduced xs s) hsig)
  simp [reduced,TypeA.residual,nb]

omit hNormalizedCenter hInducedSupport in
theorem cycleDomain (a : L.model.U × C.Residual xs s z) : (b.frame a).CycleDomain :=
  (b.frame a).cycleDomain b.cover b.cycles (b.block.reg _ (b.cw a)).complete
    (b.sections a).realize.2

theorem tested (d : b.Registered) : b.ambient.Tested := by
  have hz := b.valid
  intro a
  refine ⟨(b.sections a).realize.2,b.ambient.central (b.center d) a,?_⟩
  refine (b.frame a).bounded ?_ ?_ (hInducedSupport.out _ (d a))
    (b.cycleDomain a) ?_ ?_ ?_
  · rwa [b.rows,b.pos.kind]
  · rwa [b.rows,b.pos.kind,b.pos.sign]
  · rw [b.rows,b.pos.kind]; rfl
  · rw [b.rows,b.pos.kind]; exact b.bad.rows
  · rw [b.rows,b.pos.kind]; exact b.dim.trans (congrArg List.sum b.bad.rows)

end ParabolicFamily

end BMSZ.Theory
