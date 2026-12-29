import CombUnipotent.Howe.OccurrenceLabels
import CombUnipotent.Howe.PairedOpen

/-!
# Real Howe duality on the two one-sided smooth occurrence sets
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open Analysis (Kind)
open Analysis.RootDensity Orbit Theory.GoodParameter Theory.GoodCoinvariant
open scoped Classical

variable (P : Choices) {s : Kind} {z w : Signs} (h : dual s z w)

def occurrenceGraph : occurringSources P h ≃ occurringTargets P h :=
  ((Set.equivOfEq (source_set P h)).trans (pairedGraph P h)).trans
    (Set.equivOfEq (target_set P h).symm)

theorem occurrenceGraph_iff (x : occurringSources P h) (y : occurringTargets P h) :
    occurrenceGraph P h x = y ↔ paired P h x.val y.val := by
  let u : pairedSources P h := Set.equivOfEq (source_set P h) x
  let v : pairedTargets P h := Set.equivOfEq (target_set P h) y
  change (Set.equivOfEq (target_set P h).symm) (pairedGraph P h u) = y ↔ _
  constructor
  · intro e
    have he := congrArg Subtype.val e
    exact (pairedGraph_iff P h u v).mp (Subtype.ext he)
  intro e
  have he := congrArg Subtype.val ((pairedGraph_iff P h u v).mpr e)
  exact Subtype.ext he

theorem smooth_duality (x : occurringSources P h) (y : occurringTargets P h) :
    let X := (tower P).rep s.dual w x.val
    let Y := (tower P).rep s z y.val
    (P h).howePair.W.AtMostOne (tensor Y X) ∧
      (occurrenceGraph P h x = y ↔ (P h).howePair.Paired X Y) ∧
      ∀ f : (P h).howePair.W.V →L[ℂ] (tensor Y X).V,
        (P h).howePair.W.Intertwines (tensor Y X) f → (∃ w, f w ≠ 0) →
        Function.Surjective f ∧ IsOpenMap f := by
  have a := (member P _ x.prop.1.1).1
  have b := (member P _ y.prop.1.1).1
  refine ⟨(P h).paired_multiplicity a x.prop.1.2 b y.prop.1.2,?_,
    fun _ ↦ (P h).paired_open a x.prop.1.2 b y.prop.1.2⟩
  rw [occurrenceGraph_iff]
  exact ⟨fun k ↦ k.2.2,fun k ↦ ⟨x.prop.1.1,y.prop.1.1,k⟩⟩

end BMSZ.Howe.SmoothTower
