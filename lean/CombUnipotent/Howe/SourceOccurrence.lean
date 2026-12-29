import CombUnipotent.Howe.SourceDetection
import CombUnipotent.Howe.PairedComparison

/-!
# One-sided smooth occurrence on each normalized tower

Occurrence of a simple target of the source action can be tested by
open quotients. For a given smooth dual the same condition detects
a unique row in the paired and the coinvariant conventions.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory Theory.InducedUnitary Symplectic
open QuotientDual BMSZ.Howe

attribute [local instance] Two.model_poly

variable {S A : ClassicalGroup} {P : SchrödingerPair S A} {X : Action A.G}

theorem source_open_iff (hx : CasselmanWallach P.source (operators X)) (sx : X.Simple) :
    P.SourceOccurs X ↔ ∃ T : P.sourceMaps X, Function.Surjective T.val ∧ IsOpenMap T.val := by
  have := sx.1
  constructor
  · rintro ⟨T,w,hw⟩
    have := hx.count
    have := hx.poly
    let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
    have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
    have := hx.complete
    have := OpenCell.frechet_baire X.V
    have hc := closed_image P.source P.source_moderate hx T.val T.prop
    have he : LinearMap.range T.val.toLinearMap = ⊤ := by
      refine (sx.2 _ hc ?_).resolve_left ?_
      · rintro g _ ⟨v,rfl⟩
        exact ⟨P.sourceOperators g v,T.prop g v⟩
      intro h
      exact hw (show T.val w ∈ (⊥ : Submodule ℂ X.V) from h ▸ LinearMap.mem_range_self _ w)
    have hs : Function.Surjective T.val := LinearMap.range_eq_top.mp he
    exact ⟨T,hs,OpenCell.open_of_surjective T.val hs⟩
  rintro ⟨T,h,_⟩
  obtain ⟨x,hx'⟩ := exists_ne (0 : X.V)
  obtain ⟨w,rfl⟩ := h x
  exact ⟨T,w,hx'⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open Analysis (Kind Pairing)
open Analysis.RootDensity Orbit Theory.GoodParameter Theory.GoodCoinvariant
open Analysis.QuotientDual

variable (P : Choices) {s : Kind} {z w : Signs} (h : dual s z w)
  {X U : Action (groupAt s.dual w).G} {J : Pairing X.V U.V}
  (a : Contragredient (cover s.dual w) (operators X) (operators U) J)
  (sx : X.Simple) (su : U.Simple)

include a sx su

theorem source_paired :
    (P h).SourceOccurs X ↔ tag s.dual w (label X) ∈ pairedSources P h := by
  have := a.right.poly
  exact ((P h).source_occurrence a).trans (paired_domain P h a sx su).symm

omit sx in
theorem source_row :
    (P h).SourceOccurs X ↔
      ∃! y, (tower P).Corresponds s z w (tag s.dual w (label U)) y := by
  have := a.right.poly
  exact ((P h).source_occurrence a).trans (occurrence_iff P h (P h) a.right su).symm

theorem source_paired_unique :
    (P h).SourceOccurs X ↔ ∃! y, paired P h (tag s.dual w (label X)) y := by
  rw [source_paired P h a sx su]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y,hy,fun _ hz ↦ paired_target_unique P h hz hy⟩
  exact fun g ↦ g.exists

end BMSZ.Howe.SmoothTower
