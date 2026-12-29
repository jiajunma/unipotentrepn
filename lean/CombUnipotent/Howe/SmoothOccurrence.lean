import CombUnipotent.Howe.SmoothHead

/-!
# Occurrence in the tower

The existence of a simple quotient is a consequence of nonvanishing.
The graph comparison then gives uniqueness. There is no hypothesis
that a full lift at a specified signature has to be nonzero.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind)
open Analysis.RootDensity Orbit Theory.GoodParameter Theory.GoodCoinvariant
open Analysis (CompletedTensor pureTensor Model)
open Analysis.Symplectic

variable (P : Choices) {s : Kind} {z w : Signs} (h : dual s z w)
  {x : Index}
  (Q : SchrödingerPair (groupAt s z) (groupAt s.dual w))
  {X : Action (groupAt s.dual w).G}

theorem irr_iff {u : Kind} {v : Signs} {Y : Action (groupAt u v).G}
    (a : CasselmanWallach (cover u v) (operators Y)) :
    (tower P).Irr u v (tag u v (label Y)) ↔ Y.Simple :=
  ⟨fun h ↦ TypeAPacket.matched_simple (TypeAPacket.inverse (chosen P a)) h.2,
    fun k ↦ ⟨tagged P a,TypeAPacket.matched_simple (chosen P a) k⟩⟩

include h in
theorem occurs_of_quotient (a : (tower P).Irr s.dual w x)
    {Y : Action (groupAt s z).G} (b : Y.Simple) (q : (output P s z w x).Quotient Y) :
    (tower P).Corresponds s z w x (tag s z (label Y)) := by
  have t : CasselmanWallach (cover s z) (operators Y) :=
    smooth_quotient (d := cover s z) (member P _ (closed P h a.1)).1 q
  exact ⟨h,a,(irr_iff P t).mpr b,quotient_after q (chosen P t)⟩

include h in
theorem occurrence (a : (tower P).Irr s.dual w x) :
    (∃! y, (tower P).Corresponds s z w x y) ↔ Nontrivial (output P s z w x).V := by
  constructor
  · rintro ⟨_,⟨_,_,t,q⟩,_⟩
    exact quotient_nonzero q t.2
  intro hn
  obtain ⟨Y,_,hy,q⟩ := simple_factor (X := output P s z w x)
    (member P _ (closed P h a.1)).1
  have e := occurs_of_quotient P h a hy q
  exact ⟨_,e,fun _ g ↦ target_unique P g e⟩

include h in
theorem occurrence_iff (a : CasselmanWallach (cover s.dual w) (operators X))
    (b : X.Simple) :
    (∃! y, (tower P).Corresponds s z w (tag s.dual w (label X)) y) ↔
      Nontrivial (LiftSpace Q.ω (operators X)) :=
  (occurrence P h ((irr_iff P a).mpr b)).trans (comparison_nonzero P h Q a)

include h in
theorem correspondence_iff [PolynormableSpace ℂ X.V]
    (a : CasselmanWallach (cover s.dual w) (operators X)) (b : X.Simple)
    {Y : Action (groupAt s z).G} (c : CasselmanWallach (cover s z) (operators Y))
    (d : Y.Simple) :
    (tower P).Corresponds s z w (tag s.dual w (label X)) (tag s z (label Y)) ↔
      (Q.fullObject (operators X)).Quotient Y := by
  obtain ⟨_,e,_,_,he⟩ := lift_comparison P h (tagged P a) Q (chosen P a)
  let m : Action.Match (Q.fullObject (operators X))
      (output P s z w (tag s.dual w (label X))) := matchOfEquiv e he
  refine ⟨fun t ↦ quotient_after (quotient_before m t.2.2.2) (TypeAPacket.inverse (chosen P c)),
    fun q ↦ occurs_of_quotient P h ((irr_iff P a).mpr b) d
      (quotient_before (TypeAPacket.inverse m) q)⟩

end BMSZ.Howe.SmoothTower
