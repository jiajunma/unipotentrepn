import CombUnipotent.Theory.GoodParameterPfaffian

/-! # Translation at the invariant infinitesimal character of JAMS p. 5 -/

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

open Analysis.SectionTen Annihilator

namespace Catalog
variable {D : LocalData} [LocalAssumptions D] {M : Models}
  (b : Catalog D M) (r : M.Registered D) (k : Parameter)
  (cut : TwoSidedIdeal (b.stage k).R → Prop)

/-- The translation problem for the invariant center. In particular the
operator for the individual Pfaffian has not been prescribed. -/
def Invariant (x : M.A) : Prop :=
  (M.tower r.stable).Irr k.s k.z x ∧
    Genuine (b.stage k).native.defining ((b.position k r).action x) ∧
    ∃ q : (b.position k r).Regular x,
      Infinitesimal q.d (b.stage k).center.incl ((b.stage k).center.character k.xs) ∧
      cut (Annihilator.ideal q.d)

theorem invariant_iff (x : M.A) : b.Invariant r k cut x ↔ b.AtPoint r k cut x := by
  let P := b.point k (E := D) (b.realForm k).registered
  let A := b.adjoint k (E := D) (b.realForm k).registered
  exact and_congr_right fun hi ↦ and_congr_right fun _ ↦ exists_congr fun q ↦
    and_congr (central P A (pfaffian_zero P (b.input k)) q hi) Iff.rfl

/-- One can register a counting problem entirely in terms of the
invariant center, with the same representatives as at the full center. -/
theorem wall (g : b.Geometry r k cut)
    (h : Problems D k {x : M.A // b.Invariant r k cut x}) : b.Wall r k := by
  refine ⟨cut,g,?_⟩
  rw [show b.Invariant r k cut = b.AtPoint r k cut from
    funext fun x ↦ propext (b.invariant_iff r k cut x)] at h
  exact h

theorem representative (g : b.Geometry r k cut) (x : M.A) :
    b.Invariant r k cut x ↔ (b.position k r).Killed (b.stage k).ideal x :=
  (b.invariant_iff r k cut x).trans (identifies r g x)

end Catalog

end BMSZ.Theory.GoodParameter
