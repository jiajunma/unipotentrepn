import CombUnipotent.Cartans.RealFrameQReindexAction

/-! # A common C* source, including the change from sum to difference on good pairs -/

noncomputable section

namespace BMSZ.Counting.CartanQ
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module RealMatrix Regular Standard
open Cartans Diagonal
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {p q n t s r u : ℕ}
  {U U' : Subgroup (V ≃ₗ[ℂ] V)} {G : Type} [Fintype G]

open Langlands

namespace CShape
variable (x : CShape u G p q) (d : InC C p q)

def labels : G ≃ Letters x.t ⊕ Planes x.s x.r :=
  (Fintype.equivOfCardEq x.rank.symm).trans (regroup x.t x.s x.r)

def adjustment : SignedPerm (Letters x.t ⊕ Planes x.s x.r) :=
  Roots.blocks (alternate (Fin x.t),1)

abbrev source := Langlands.order x.order x.labels
abbrev commonOrder := (x.matrix.source x.source).symm.trans (Fintype.equivFin _)
abbrev Common (C : ClassicalSpace V) := Marked C x.matrix x.source x.commonOrder

def point : x.Common C := (x.origin d).reindex x.labels x.adjustment x.commonOrder

theorem local_action (w : CartanSp.Cross (Letters u) G) :
    localAction x.labels x.adjustment w = x.physical.into w := rfl

theorem exhaustive (z : x.Common C) : ∃ w, (x.point d).Related z w := by
  obtain ⟨y,rfl⟩ := Marked.reindex_onto (o := x.chamber) x.labels x.adjustment x.commonOrder z
  obtain ⟨w,hw⟩ := x.complete d y
  exact ⟨w,(Marked.reindex_related _ _ _ _ _ w).mpr hw⟩

theorem via (w : CartanSp.Cross (Letters u) G) (f : V ≃ₗ[ℂ] V) :
    (x.point d).Via (x.point d) w f ↔
      (x.origin d).Via (x.origin d) (x.physical.into w) f :=
  Marked.reindex_via _ _ _ _ _ w f

theorem fixed (w : CartanSp.Cross (Letters u) G) :
    w ∈ (actual d x).stab ↔ (x.point d).Related (x.point d) w :=
  (exists_congr (x.via d w)).symm

end CShape

end BMSZ.Counting.CartanQ
