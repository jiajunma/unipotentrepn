import CombUnipotent.Theory.GoodIntegralOscillatorGroups

/-! # The oscillator intertwiner at every occurrence of a pair of forms -/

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

variable [LocalAssumptions D]
  {s t : Kind} {z w : Signs} {X Y : Stage}

/-- Reduce any assertion about a realized group and its coordinates to
the corresponding assertion for the single catalog entry. -/
theorem at_position (r : M.Registered D) (x : Position (b.charts r) X s z)
    (P : ∀ S : ClassicalGroup, (S.G ≃* M.G s z) → Prop)
    (h : ∀ e, P (b s z e).base (b s z e).chart) :
    P X.toClassicalGroup x.group := by
  let Q (X : Stage) (s : Kind) (z : Signs) (u : Position (b.charts r) X s z) :=
    ∀ P : ∀ S : ClassicalGroup, (S.G ≃* M.G s z) → Prop,
      (∀ e, P (b s z e).base (b s z e).chart) → P X.toClassicalGroup u.group
  refine b.every r (P := Q) ?_ x P h
  intro k c P h
  rw [b.sameGroup]
  exact h k.valid

variable (r : (models b).Registered D)
  (x : Position ((catalog b).charts r) X s z)
  (y : Position ((catalog b).charts r) Y s.dual w)

theorem realizes_at (P : Standard X.toClassicalGroup Y.toClassicalGroup) :
    Realizes x.group y.group ((models b).W s z w) P := by
  revert P
  refine at_position (catalog b) r x
    (fun S i ↦ ∀ P : Standard S Y.toClassicalGroup,
      Realizes i y.group ((models b).W s z w) P) ?_
  intro e
  refine at_position (catalog b) r y
    (fun A j ↦ ∀ P : Standard (b s z e).base A,
      Realizes (b s z e).chart j ((models b).W s z w) P) ?_
  intro f P
  rw [on_pair b e f]
  exact realFormAction_realizes _ _ P

theorem realization {xs : DualPart} {q : Signs} (F : Y.Family U R t xs q)
    (k : Cases t xs) (e : F.S k = X.toClassicalGroup) :
    ((models b).tensors r.stable).Realization x y (place F k e).Ω := by
  obtain ⟨i,hi⟩ := realizes_at b r x y (selected F k e)
  obtain ⟨a,ha⟩ := place_eq F k e
  refine ⟨a.trans i,fun g h z ↦ ?_⟩
  exact (congrArg i (ha (g,h) z)).trans (hi g h (a z))

end OscillatorChoice

end BMSZ.Theory.GoodIntegral
