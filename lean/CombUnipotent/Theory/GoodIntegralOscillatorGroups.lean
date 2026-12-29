import CombUnipotent.Theory.GoodIntegralOscillatorModels

/-! # Recovering all group inputs from the native Lie models and smooth categories -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis
open Analysis (Kind Model)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.Heisenberg Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open Module

namespace OscillatorChoice

attribute [local instance] ClassicalGroup.locally

variable {S A U R : ClassicalGroup}

variable {D : LocalData} {M : Models} (b : Catalog D M)

open GoodOscillator

variable (u : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))

def lie : LieModels (catalog b) := fun s z v ↦
  let a := u s z v
  { iso := a.iso
    directions := a.directions
    indexes := a.indexes
    diagram := a.diagram
    roots := a.roots
    evaluations := a.evaluations
    normalized := a.normalized }

include u in
theorem constants : b.Constants := by
  intro s z v c
  let f := b s z v
  obtain ⟨i,hi⟩ := (u s z v).indexes _ ((invariant f.F).algebraMap_mem c)
  refine ⟨i,?_⟩
  rw [← f.input i,hi]
  rfl

include h in
theorem weak (s z v) : WeakCategory (catalog b s z v) := by
  have p := h s z v
  exact ⟨p.poly,p.count,p.complete,p.strong,p.smooth,p.lines,p.twists⟩

include u h in
theorem conditions : Conditions (catalog b) :=
  ⟨weak b h,pairs b,nonzero b,constants (catalog b) (lie b u)⟩

include u h in
theorem groups : GoodDifferential.Groups (catalog b) :=
  (conditions b u h).groups (lie b u)

end OscillatorChoice

end BMSZ.Theory.GoodIntegral
