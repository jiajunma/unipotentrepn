import CombUnipotent.Theory.PrincipalFlagCover

/-! # A unique lift of each unipotent defining matrix in the metaplectic flag -/

noncomputable section

namespace BMSZ.Theory.PrincipalFlag
open GoodUnitary (Slots)
open FineMatrix (Frame Model)
open FineRefine (minimal inclusion factors)
open SplitVogan (Torus Character)
open ClassicalSpace (Coord)
open scoped Classical Matrix

open Analysis.SectionTen.InductionStep
open FineMatrix.Native (restricted full character)
variable {n r : ℕ} {b : DualPart} {S : ClassicalGroup}
    {F : Frame S.space n} {e : Fin n ≃ Slots b}
open Counting Counting.BlockSigns Orbit
open GenuineCartan (group orientation phase torus Basis refined refined_factors native inducing)
namespace Cover
variable (d : S.CoverData) (hm : S.sig.kind = .M) (B : Basis F)
    (u : (full S).Lift F e (character S d))

theorem acts (t : group n) :
    B.coordinate ((full S).act (refined d hm B u t).val) =
      GenuineCartan.axis n (torus n t) :=
  (native d hm B u).matrix_lift t

theorem acts_one (t : group n) (h : torus n t = 1) :
    (full S).act (refined d hm B u t).val = 1 := by
  apply B.coordinate.injective
  rw [acts,h,map_one,map_one]

include hm B in
theorem separate (x y : minimal (full S) F e) (he : (full S).act x.val = (full S).act y.val)
    (hp : (root u x : ℂ) = (root u y : ℂ)) : x = y := by
  have hi := (native d hm B u).unique (inclusion _ _ _ x) (inclusion _ _ _ y)
    (congrArg B.coordinate he) hp
  have h := congrArg Subtype.val hi
  exact Subtype.ext h

theorem faithful : Function.Injective (fun x : (cartan d hm B u).kernel ↦ (full S).act x.val.val) := by
  intro x y he
  refine Subtype.ext (separate d hm B u _ _ he ?_)
  exact ((unit d hm B u x.val).mp x.property).2.trans ((unit d hm B u y.val).mp y.property).2.symm

theorem lift (g : minimal (full S) F e)
    (h : IsNilpotent (((full S).act g.val).val.toLinearMap - 1)) :
    ∃! x : (cartan d hm B u).kernel, (full S).act x.val.val = (full S).act g.val := by
  let x := (cartan d hm B u).remove g
  have hx : (full S).act x.val.val = (full S).act g.val := by
    change (full S).act ((refined d hm B u ((cartan d hm B u).torus g)).val⁻¹ * g.val) = _
    rw [map_mul,map_inv,acts_one d hm B u _ ((genuine_unipotent B g).mp h),inv_one,one_mul]
  exact ⟨x,hx,fun y hy ↦ faithful d hm B u (hy.trans hx.symm)⟩

end Cover

end BMSZ.Theory.PrincipalFlag
