import CombUnipotent.Theory.GoodParameterTransport

/-! # JAMS p. 5 on arbitrary actions in the smooth category -/

noncomputable section

namespace BMSZ.Theory.GoodParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds

open Analysis.SectionTen

namespace Catalog
variable {D : LocalData} [LocalAssumptions D] {M : Models}
  (b : Catalog D M) (r : M.Registered D) (k : Parameter)
  (cut : TwoSidedIdeal (b.stage k).R → Prop)
  (g : b.Geometry r k cut)

include g in
theorem test {x : M.A} (q : (b.position k r).Regular x)
    (hi : (M.tower r.stable).Irr k.s k.z x)
    (hg : Genuine (b.stage k).native.defining ((b.position k r).action x)) :
    (b.position k r).Killed (b.stage k).ideal x ↔
      Infinitesimal q.d (b.stage k).center.incl ((b.stage k).center.character k.xs) ∧
      cut (Annihilator.ideal q.d) := by
  rw [← b.representative r k cut g x]
  constructor
  · rintro ⟨_,_,v,h,c⟩
    rw [q.agree v]
    exact ⟨h,c⟩
  exact fun h ↦ ⟨hi,hg,q,h⟩

variable {Y : Action (M.G k.s k.z)} (hy : Y ∈ (M.atlas k.s k.z).cw) (hs : Y.Simple)
  (hg : Genuine (b.stage k).native.defining ((b.position k r).pull Y))
  {d : (b.stage k).R →ₐ[ℂ] Module.End ℂ Y.V}
  (e : Compatible (b.stage k).dirs ((b.position k r).pull Y) d)
  (a : SmoothCategory (M.representatives r.stable) (b.charts r))

include g hy hs hg e a

/-- The characterization after (2.2), with the invariant central
character and the geometric input imposed only on the ordinary
representatives. The action on the left may be any realization. -/
theorem special_iff :
    b.Special r k Y ↔
      Infinitesimal d (b.stage k).center.incl ((b.stage k).center.character k.xs) ∧
      cut (Annihilator.ideal d) := by
  obtain ⟨x,hx,⟨i⟩⟩ := (M.atlas k.s k.z).complete Y hy
  have hr := a.differentiated (b.position k r)
  obtain ⟨q⟩ := hr _ hx
  have ho := Position.transfer (K := ∅) hr i hx hs hg e
    (fun _ ht ↦ False.elim ht)
  let P := b.point k (E := D) (b.realForm k).registered
  refine Iff.trans ?_ ((b.test r k cut g q ho.1 ho.2.1).trans
    (and_congr (samePoint q i e P).symm (by rw [sameIdeal q i e])))
  constructor
  · rintro ⟨_,_,_,_,hj,hk⟩
    exact Position.transfer hr i hx hs hg hj hk
  intro h
  have hk := ((q.killed_iff _).mp h).2.2
  rw [← Annihilator.coe,← sameIdeal q i e] at hk
  exact ⟨hy,hs,hg,d,e,fun t ht ↦ Annihilator.mem.mp (hk ht)⟩

end Catalog

end BMSZ.Theory.GoodParameter
