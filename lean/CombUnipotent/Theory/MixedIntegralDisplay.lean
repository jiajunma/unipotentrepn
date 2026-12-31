import CombUnipotent.Theory.MixedIntegralAtMatrix
import CombUnipotent.Theory.MixedIntegralCatalog

/-! # Indices of the actual linear and residual factors before normalized induction -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

namespace MixedIntegral.Metric
variable {G : Type} [_root_.Group G] {X Y : Action G} (A : Metric Y) (e : Action.Match X Y)

def along : Metric X where
  form := {
    B x y := A.form.B (e.f x) (e.f y)
    add x y z := by rw [map_add,A.form.add]
    smul c x y := by rw [map_smul,A.form.smul]
    herm x y := A.form.herm _ _ }
  continuous := A.continuous.comp ((e.f.continuous.comp continuous_fst).prodMk
    (e.f.continuous.comp continuous_snd))
  positive x _ h := A.positive _ Submodule.mem_top
    (fun he ↦ h (e.top.injective (he.trans (map_zero _).symm)))
  invariant g x y := by
    change A.form.B (e.f _) (e.f _) = _
    rw [e.intertwines,e.intertwines]
    exact A.invariant _ _ _

end MixedIntegral.Metric

open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodDifferential

open GoodIntegral

open MeasureTheory
namespace MixedParameter.Direct

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] {M : Models} {b : Catalog D M}
  {r : M.Registered} {f : Key → Bool} {k : Key} {L : A.Linear}
  {F : TypeAPacket.Linear.Family L} {d : Segment.Data F} {p : Flag b k}
  (H : Direct b r f k d p) (v : b.Realized r)

/-- The source for the matrix sections before transport to the ambient
action. Its second index has exactly the original label. -/
def display (x : Paints k) : MatrixBundle.Source b r f k d.segments :=
  (d.index (H.input v x).1,(residual_classes b r f k).symm (H.input v x).2)

def pair (x : Paints k) : TypeAPacket.Linear.Paint L × residual b r k :=
  (d.index.symm (H.display v x).1,residual_classes b r f k (H.display v x).2)

theorem pair_eq (x : Paints k) : H.pair v x = H.input v x :=
  Prod.ext (d.index.symm_apply_apply _) ((residual_classes b r f k).apply_symm_apply _)

theorem at_label (x : Paints k) :
    (H.display v x).2.val = v.label (reducedParameter k p.fits) x.2 := rfl

end MixedParameter.Direct

end BMSZ.Theory
