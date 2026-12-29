import CombUnipotent.Howe.PairedHead
import CombUnipotent.Howe.PairedLabels

/-!
# Comparison of the two occurrence graphs on every chosen tower

The output label is unchanged. On the source one passes from the
paired representation to its specified smooth dual. The domain of
the paired graph is detected by nonvanishing of that full lift.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open Analysis (Kind Pairing)
open Analysis.RootDensity Orbit Theory.GoodParameter Theory.GoodCoinvariant
open Analysis.QuotientDual
open scoped Classical

variable (P : Choices) {s : Kind} {z w : Signs} (h : dual s z w)
  {X U : Action (groupAt s.dual w).G} {J : Pairing X.V U.V}
  (a : Contragredient (cover s.dual w) (operators X) (operators U) J)
  (sx : X.Simple) (su : U.Simple)

include a sx su

theorem paired_corresponds {Y : Action (groupAt s z).G}
    (hy : CasselmanWallach (cover s z) (operators Y)) (sy : Y.Simple) :
    paired P h (tag s.dual w (label X)) (tag s z (label Y)) ↔
      (tower P).Corresponds s z w (tag s.dual w (label U)) (tag s z (label Y)) := by
  have := a.right.poly
  exact (paired_iff P h a.left hy).trans
    (((P h).paired_iff_quotient a sx su hy sy).trans
      (correspondence_iff P h (P h) a.right su hy sy).symm)

theorem paired_row (y : Index) :
    paired P h (tag s.dual w (label X)) y ↔
      (tower P).Corresponds s z w (tag s.dual w (label U)) y := by
  have hi (hy : (tower P).Irr s z y) :
      paired P h (tag s.dual w (label X)) y ↔
        (tower P).Corresponds s z w (tag s.dual w (label U)) y := by
    obtain ⟨c,e⟩ := member P _ hy.1
    have r := paired_corresponds P h a sx su c hy.2
    exact Eq.mp (congrArg (fun t : Index ↦ paired P h (tag s.dual w (label X)) t ↔
      (tower P).Corresponds s z w (tag s.dual w (label U)) t) e) r
  exact ⟨fun g ↦ (hi ⟨g.2.1,g.2.2.2.2.2.1⟩).mp g,fun g ↦ (hi g.2.2.1).mpr g⟩

theorem paired_domain :
    tag s.dual w (label X) ∈ pairedSources P h ↔
      Nontrivial (LiftSpace (P h).ω (operators U)) := by
  have := a.right.poly
  rw [← occurrence_iff P h (P h) a.right su]
  constructor
  · rintro ⟨y,hy⟩
    have r := (paired_row P h a sx su y).mp hy
    exact ⟨y,r,fun _ g ↦ target_unique P g r⟩
  rintro ⟨y,hy,_⟩
  exact ⟨y,(paired_row P h a sx su y).mpr hy⟩

set_option maxHeartbeats 800000 in
theorem paired_graph_value (hx : tag s.dual w (label X) ∈ pairedSources P h) :
    ∃ hu : tag s.dual w (label U) ∈ sources P s z w,
      (pairedGraph P h ⟨_,hx⟩).val = (graph P h ⟨_,hu⟩).val := by
  let x : pairedSources P h := ⟨_,hx⟩
  have r := (paired_row P h a sx su (pairedGraph P h x).val).mp
    ((pairedGraph_iff P h x (pairedGraph P h x)).mp rfl)
  have hu := mem_sources P r
  exact ⟨hu,congrArg Subtype.val ((graph_iff P h ⟨_,hu⟩ ⟨_,_,r⟩).mpr r).symm⟩

end BMSZ.Howe.SmoothTower
