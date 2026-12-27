import CombUnipotent.Theory.GoodParameterEquiv

/-! # The associated-variety cut on the actual irreducible representatives -/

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

open Analysis.SectionTen TypeAPacket

namespace Catalog
variable {D : LocalData} [LocalAssumptions D] {M : Models}
  (b : Catalog D M) (r : M.Registered D) (k : Parameter)
  (cut : TwoSidedIdeal (b.stage k).R → Prop)

/-- The geometric input at the half-neutral infinitesimal character.
The cutoff on two-sided ideals is the one by the closure of the
complex dual orbit. -/
def Geometry : Prop :=
  ∀ (x : M.A) (q : (b.position k r).Regular x),
    (M.tower r.stable).Irr k.s k.z x →
    Genuine (b.stage k).native.defining ((b.position k r).action x) →
    Infinitesimal q.d (Subalgebra.center ℂ (b.stage k).R).val (b.character k) →
    (IsCoatom (Annihilator.ideal q.d) ↔ cut (Annihilator.ideal q.d))

/-- The indices at the translation wall test the actual differentiated
action, its full central character and its associated variety. -/
def AtPoint (x : M.A) : Prop :=
  (M.tower r.stable).Irr k.s k.z x ∧
    Genuine (b.stage k).native.defining ((b.position k r).action x) ∧
    ∃ q : (b.position k r).Regular x,
      Infinitesimal q.d (Subalgebra.center ℂ (b.stage k).R).val (b.character k) ∧
      cut (Annihilator.ideal q.d)

abbrev Point := {x : M.A // b.AtPoint r k cut x}

variable {b k cut} (h : b.Geometry r k cut)

include h in
theorem identifies (x : M.A) :
    b.AtPoint r k cut x ↔ (b.position k r).Killed (b.stage k).ideal x := by
  refine and_congr_right fun hi ↦ and_congr_right fun hg ↦ exists_congr fun q ↦ ?_
  let u := LocalAssumptions.duflo _ (b.realForm k).registered
  have := hi.2.1
  refine Iff.trans ?_ ((annihilator_iff u _ q.d).symm.trans (kernel_iff u _ q.d).symm)
  exact and_congr_right fun hc ↦ (h x q hi hg hc).symm

variable (a : SmoothCategory (M.representatives r.stable) (b.charts r))

def pointClasses : b.Point r k cut ≃ (b.charts r).Unip k.xs k.s k.z :=
  (Equiv.subtypeEquivRight (identifies r h)).trans (b.indices r k a)

theorem unchanged (x : b.Point r k cut) : (pointClasses r h a x).val = x.val := rfl

end Catalog

end BMSZ.Theory.GoodParameter
