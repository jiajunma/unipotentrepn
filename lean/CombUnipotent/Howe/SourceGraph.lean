import CombUnipotent.Howe.SourceDuality

/-!
# The paired graph at an arbitrary simple smooth source

Both statements use a single source representation. The bridge to
diagonal coinvariants supplies its own smooth dual on the same cover.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open Analysis (Kind)
open Analysis.RootDensity Orbit Theory.GoodParameter Theory.GoodCoinvariant

variable (P : Choices) {s : Kind} {z w : Signs} (h : dual s z w)
  {X : Action (groupAt s.dual w).G}
  (a : CasselmanWallach (cover s.dual w) (operators X)) (sx : X.Simple)

include a sx

theorem source_unique_label :
    (P h).SourceOccurs X ↔ ∃! y, paired P h (tag s.dual w (label X)) y :=
  source_paired_unique P h a.dual_pairing sx (a.dual_pairing.simple_iff.mp sx)

theorem source_dual_row (y : Index) :
    paired P h (tag s.dual w (label X)) y ↔
      (tower P).Corresponds s z w (tag s.dual w (label a.smoothDual)) y :=
  paired_row P h a.dual_pairing sx (a.dual_pairing.simple_iff.mp sx) y

theorem source_graph (hX : (P h).SourceOccurs X) :
    ∃ (hx : tag s.dual w (label X) ∈ pairedSources P h)
      (hu : tag s.dual w (label a.smoothDual) ∈ sources P s z w),
      (pairedGraph P h ⟨_,hx⟩).val = (graph P h ⟨_,hu⟩).val := by
  have su := a.dual_pairing.simple_iff.mp sx
  have hx := (source_paired P h a.dual_pairing sx su).mp hX
  exact ⟨hx,paired_graph_value P h a.dual_pairing sx su hx⟩

end BMSZ.Howe.SmoothTower
