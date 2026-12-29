import CombUnipotent.Analysis.NativeRallisFixedAmbient

/-! # Keeping the ambient oscillator while changing the two outer blocks -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open Moment.Cycle.Stabilizer.FamilyBounds
open scoped Classical

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}

variable {S X Y : ClassicalGroup} {l m n j k t : ℕ}
  (a : Diagram S A U R l m n) (b : Diagram S X Y R j k t)

/-- Retain the ambient dual pair of the second diagram and use the first
diagram for the two smaller dual pairs and the orthogonal embeddings. -/
def reblock : Diagram S A U R l m t where
  first := a.first
  second := a.second
  ambient := b.ambient
  D := a.D
  D' := a.D'
  D₀ := b.D₀
  src := a.src
  tgt := a.tgt
  mp := a.mp
  space := a.space
  j := a.j
  ι := a.ι
  diagonal := a.diagonal
  genuine := a.genuine

theorem reblock_phases (ha : a.Phases) (hb : b.Phases) : (reblock a b).Phases :=
  ⟨ha.middle,ha.source,ha.target,hb.large,ha.first,ha.second,hb.ambient⟩

theorem reblock_same : (reblock a b).ambient = b.ambient ∧
    (reblock a b).j = a.j ∧ (reblock a b).ι = a.ι ∧ (reblock a b).space = a.space :=
  ⟨rfl,rfl,rfl,rfl⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
