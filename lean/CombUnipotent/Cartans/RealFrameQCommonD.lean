import CombUnipotent.Cartans.RealFrameQCommonC

/-! # A common oriented D* source with the simultaneous parity subgroup -/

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

namespace DShape
variable (x : DShape u G) (d : InD C (2*u+Fintype.card G))

def labels : G ≃ Letters x.t ⊕ Fin x.k := Fintype.equivOfCardEq x.rank.symm

abbrev source := Langlands.order x.order x.labels
abbrev commonOrder := (x.matrix.source x.source).symm.trans (Fintype.equivFin _)
abbrev Common (C : ClassicalSpace V) := Marked C x.matrix x.source x.commonOrder

def point : x.Common C := (x.origin d).reindex x.labels 1 x.commonOrder

theorem local_action (w : Wreath.joint (Letters u) G) :
    localAction x.labels 1 w.val = x.physical.into w := by
  rw [localAction,one_mul,inv_one,mul_one]
  rfl

omit [FiniteDimensional ℂ V] in
theorem preserve (y : x.Local C) :
    (y.reindex x.labels 1 x.commonOrder).read = y.read := by
  rw [Marked.read_reindex,change]
  rw [show ((1,1) : CartanSp.Cross (Letters u) (Letters x.t ⊕ Fin x.k)) = 1 from rfl,
    map_one,mul_one]

theorem preferred : (x.point d).preferred := by
  rw [Marked.preferred_iff,point,x.preserve,x.start d,map_one]

theorem exhaustive (z : x.Common C) (h : z.preferred) :
    ∃ w : Wreath.joint (Letters u) G, (x.point d).Related z w.val := by
  obtain ⟨y,rfl⟩ := Marked.reindex_onto (o := x.chamber) x.labels 1 x.commonOrder z
  rw [Marked.preferred_iff,x.preserve] at h
  obtain ⟨w,hw⟩ := x.complete d y (y.preferred_iff.mpr h)
  refine ⟨w,(Marked.reindex_related _ _ _ _ _ w.val).mpr ?_⟩
  rw [x.local_action]
  exact hw

theorem via (w : Wreath.joint (Letters u) G) (f : V ≃ₗ[ℂ] V) :
    (x.point d).Via (x.point d) w.val f ↔
      (x.origin d).Via (x.origin d) (x.physical.into w) f := by
  rw [point,Marked.reindex_via,x.local_action]

theorem fixed (w : Wreath.joint (Letters u) G) :
    w ∈ (actual d x).stab ↔ (x.point d).Related (x.point d) w.val :=
  (exists_congr (x.via d w)).symm

end DShape

end BMSZ.Counting.CartanQ
