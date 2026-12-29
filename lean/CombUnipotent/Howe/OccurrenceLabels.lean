import CombUnipotent.Howe.SourceGraph
import CombUnipotent.Howe.TargetDuality

/-!
# The two projections of the paired graph

The occurrence tests below each quantify over maps equivariant for
only one of the two factors.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open Analysis (Kind)
open Analysis.RootDensity Orbit Theory.GoodParameter Theory.GoodCoinvariant
open scoped Classical

variable (P : Choices) {s : Kind} {z w : Signs} (h : dual s z w)

def occurringSources : Set Index :=
  {x | (tower P).Irr s.dual w x ∧ (P h).SourceOccurs ((tower P).rep s.dual w x)}

def occurringTargets : Set Index :=
  {y | (tower P).Irr s z y ∧ (P h).TargetOccurs ((tower P).rep s z y)}

theorem target_paired {Y : Action (groupAt s z).G}
    (b : CasselmanWallach (cover s z) (operators Y)) (sy : Y.Simple) :
    (P h).TargetOccurs Y ↔ tag s z (label Y) ∈ pairedTargets P h := by
  rw [(P h).target_occurs_iff_paired b sy]
  constructor
  · rintro ⟨X,k⟩
    have a : CasselmanWallach (cover s.dual w) (operators X) := k.1
    exact ⟨_,(paired_iff P h a b).mpr k⟩
  rintro ⟨x,k⟩
  obtain ⟨a,e⟩ := member P _ k.1
  refine ⟨_,(paired_iff P h a b).mp ?_⟩
  erw [e]
  exact k

theorem source_set : occurringSources P h = pairedSources P h := by
  ext x
  constructor
  · rintro ⟨⟨hx,sx⟩,k⟩
    obtain ⟨a,e⟩ := member P _ hx
    rw [← e]
    exact (source_paired P h a.dual_pairing sx (a.dual_pairing.simple_iff.mp sx)).mp k
  rintro ⟨y,k⟩
  have a := (member P _ k.1).1
  exact ⟨⟨k.1,k.2.2.2.1⟩,((P h).source_occurs_iff_paired a k.2.2.2.1).mpr ⟨_,k.2.2⟩⟩

theorem target_set : occurringTargets P h = pairedTargets P h := by
  ext y
  constructor
  · rintro ⟨⟨hy,sy⟩,k⟩
    obtain ⟨b,e⟩ := member P _ hy
    rw [← e]
    exact (target_paired P h b sy).mp k
  rintro ⟨x,k⟩
  exact ⟨⟨k.2.1,k.2.2.2.2.2.1⟩,(P h).target_of_paired k.2.2⟩

theorem target_unique_label {Y : Action (groupAt s z).G}
    (b : CasselmanWallach (cover s z) (operators Y)) (sy : Y.Simple) :
    (P h).TargetOccurs Y ↔ ∃! x, paired P h x (tag s z (label Y)) := by
  rw [target_paired P h b sy]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,hx,fun _ hy ↦ paired_source_unique P h hy hx⟩
  exact fun g ↦ g.exists

end BMSZ.Howe.SmoothTower
