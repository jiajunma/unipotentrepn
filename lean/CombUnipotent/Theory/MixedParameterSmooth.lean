import CombUnipotent.Theory.MixedParameterFamily

/-! # The intrinsic ideal and normalized induction on the section action -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

open Analysis.SectionTen

variable {D : LocalData} [LocalAssumptions D] {M : Models} {b : Catalog D M}
  {k : Key} (u : b.Categories) {X Y : Action (M.G k.s k.z)}

include u in
theorem actual_intrinsic (hx : X ∈ (M.atlas k.s k.z).cw)
    (m : Action.Match X Y) (h : intrinsic b k Y) : intrinsic b k X := by
  obtain ⟨hy,hs,hg,d',hd',hk⟩ := h
  obtain ⟨d,hd⟩ := (u k.s k.z k.valid).derived X hx
  change Compatible (model b k).dirs (pull b k X) d at hd
  have hi (g : (model b k).base.G) (x : X.V) :
      m.f (pull b k X g x) = pull b k Y g (m.f x) :=
    m.intertwines ((model b k).chart g) x
  refine ⟨hx,TypeAPacket.matched_simple (TypeAPacket.inverse m) hs,?_,d,hd,?_⟩
  · intro s g he hn x
    apply m.top.injective
    rw [hi,hg s g he hn,map_neg]
  have := (u k.s k.z k.valid).poly Y hy
  have : SeparatingDual ℂ Y.V := Analysis.SectionTen.Moment.separating
  have hv := hd.intertwine hd' m.f hi
  intro t ht x
  apply m.top.injective
  rw [hv,hk t ht,map_zero]

namespace Bundle
open Verified
variable {D : LocalData} [LocalAssumptions D] {M : Models} {b : Catalog D M}
  {r : M.Registered D} {f : Key → Bool} {k : Key} {L : A.Linear}
  {F : TypeAPacket.Linear.Family L} {c : TypeAPacket.Linear.Segments F} {p : Flag b k}
  (H : Bundle b r f k c p)

include H in
theorem equality (u : b.Categories) (x : c.problem.model.U × residual b r k)
    (j : intrinsic b k (M.rep k.s k.z (H.label x))) :
    ∃ y : intrinsic b k (H.action x),
      Quotient.mk (Paper.iso _) ⟨_,j⟩ = Quotient.mk (Paper.iso _) ⟨_,y⟩ :=
  ⟨actual_intrinsic u (H.smooth x) (H.identifies x) j,
    Quotient.sound (show Nonempty (Action.Match (M.rep k.s k.z (H.label x)) (H.action x)) from
      ⟨TypeAPacket.inverse (H.identifies x)⟩)⟩

theorem normalized (x : c.problem.model.U × residual b r k) :
    FromLevi k.s c.family x.1 (M.rep k.s (reduced k.xs k.s k.z) x.2.val) (H.action x) :=
  (H.data.sections x).realize.1.pull (H.identifies x)

end Bundle

end BMSZ.Theory.MixedParameter
