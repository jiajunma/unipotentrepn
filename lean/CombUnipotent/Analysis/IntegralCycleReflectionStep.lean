import CombUnipotent.Analysis.IntegralCycleReflectionStage

/-! # The selected summand and the full induction invariant in Section 10 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep Symplectic BMSZ.Orbit.SYD
open scoped Classical Fibres
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

universe u
variable {G : Type} [Group G] {S A : Stage} {x : ℕ} {xs ys : DualPart}
  {s : PolarOrbit.Cover G S.space} {η : G →* ℂ} {O : OrbitRanks S.V ys}
  {ρ : S.native.K → G} {I : Type*} [Fintype I] {P : Paths S.V S.G I}
  (J : Indexed s O) (hρ : Covers s ρ) (hn : Normal s η) (hc : Correction s η)
  {Y : Smooth S} {X : Smooth A} {p : Paint (x :: xs)}
  (T : InductionStep.Theta S X x) (c : T.Characters p)
  (hs : p.Realizes S) (ha : p.tail.Realizes A) (hd : 2 ≤ S.sig.dim)
  (hp : P.Doubles) (hm : ∀ k, s.rep (ρ k) = (S.native.defining.data.rep k).val)

/-- The two bounds and single weak total attached to a program. -/
structure RowBounds (B : Program S A) where
  first : Signs × Bool → LiftClasses
  second : Signs × Bool → LiftClasses
  marked : Signs × Bool → MarkedCycle
  first_le : ∀ i ∈ tests S.sig.kind B.orbit.sum,
    0 < A.order + (B.orbit.sum : ℝ) - S.sig.kind.dual.nu (A.signs.1+A.signs.2 : ℕ) →
    Comparison (first i) (marked i)
      (MYD.formula S.sig.kind B.orbit A.signs i.1 (SectionTen.source A.cycle i.2))
  second_le : ∀ i ∈ tests S.sig.kind B.orbit.sum,
    let d := A.order + (B.orbit.sum : ℝ) - S.sig.kind.dual.nu (A.signs.1+A.signs.2 : ℕ)
    let z := finalSig S.sig.kind B.orbit A.signs
    S.sig.kind.nu B.orbit.sum - (z.1+z.2 : ℕ) <
        ((A.signs.1+A.signs.2 : ℕ) : ℝ) - S.sig.kind.nu B.orbit.sum -
          loss S.sig.kind.delta d →
    (second i).Upper ∧ (second i).weak (second i).predicted =
      forget (secondMap S.sig.kind B.orbit A.signs i.1 (marked i))
  total : ∑ i ∈ tests S.sig.kind B.orbit.sum, (second i).weak (second i).integral =
    doubleFactor S.sig.kind • InducedWeak S.sig.kind B.orbit A.signs A.cycle

theorem row_margin (B : Program S A) (a : Successor S A x) (h : Predecessor A) :
    -(kappa S.sig.kind B.orbit.sum (A.signs.1+A.signs.2) : ℝ) - 1 < A.order := by
  rw [B.setup.good.kappa_real B.setup.part.sorted B.setup.size,← B.dim]
  exact (a.over h).2

theorem RowBounds.agree {B : Program S A} (w : RowBounds B) (a : Successor S A x)
    (h : Predecessor A) :
    ∀ i ∈ tests S.sig.kind B.orbit.sum, (w.first i).Agree ∧ (w.second i).Agree :=
  LiftClasses.theorem_10_2 B.setup (row_margin B a h) B.member w.first w.second w.marked
    w.first_le w.second_le w.total

/-- Identity of the smooth input to the last twist and of the predicted
upper class with two entries in the family of tests. -/
def selected (P : Paths S.V S.G I) (η : G →* ℂ)
    {Z : Type} [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
    (u : S.G →* (Z →L[ℂ] Z)) {B : Program S A} (w : RowBounds B) : Prop :=
  ∃ (F : Layers S.V Z) (f : Layers.Good P S.native.K.subtype (⇑u) F)
    (X Z Y : (full s O).K),
    w.first B.index = LiftClasses.stabilizers s O X ((associated J hρ).value f.compact) Z Y ∧
    (Y,predicted B) ∈ paired s O S.sig.kind η

theorem selected.admits {Z : Type} [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
    {u : S.G →* (Z →L[ℂ] Z)} {B : Program S A} {w : RowBounds B}
    (m : selected J hρ P η u w) (a : Successor S A x) (h : Predecessor A) :
    Stabilizer.admits J hρ P η u (predicted B) := by
  obtain ⟨F,f,X,L,Y,he,hp⟩ := m
  have hw := (w.agree a h B.index B.in_tests).1
  rw [he] at hw
  have hm : (associated J hρ).value f.compact = Y := hw.2.1
  exact ⟨F,f,hm.symm ▸ hp⟩

include hn hc hp hm c in
theorem step_pair (h : Predecessor A) (w : RowBounds (p.program hs ha hd))
    (m : selected J hρ P η (Symplectic.full T.Ω T.input) w) :
    RealizedPair J hρ P η T.rep :=
  output_pair J hρ hn hc T c hs ha hd hp hm (selected.admits J hρ m T.descent h)

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
