import CombUnipotent.Theory.MixedParameterFlagSections

/-! # The supplied section actions on the actual linear segment family -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

variable {D : LocalData} [LocalAssumptions D] {M : Models}
  {L : A.Linear} {F : TypeAPacket.Linear.Family L}

/-- A normalized induction family at the fixed geometric flag. The input
is a family of smooth actions, before choosing ambient labels. -/
structure Bundle (b : Catalog D M) (r : M.Registered D) (f : Key → Bool) (k : Key)
    (c : TypeAPacket.Linear.Segments F) (p : Flag b k) where
  rows : L.rows = bad k.xs k.s
  field : L.quaternionic = quaternionic k.s
  filtration : L.model.Filtration
  families : L.model.FamiliesA
  cartans : L.Cartans
  action : c.problem.model.U × residual b r k → Action (M.G k.s k.z)
  smooth : ∀ x, action x ∈ (M.atlas k.s k.z).cw
  sections : ∀ x, Flag.AtFlag (charts b r f) (stage b k (f k)) p.P k.z
    (reduced k.xs k.s k.z) c.family x.1 x.2.val (position b r f k) (action x)

namespace Bundle
open Verified
variable {D : LocalData} [LocalAssumptions D] {M : Models} {b : Catalog D M}
  {r : M.Registered D} {f : Key → Bool} {k : Key} {L : A.Linear}
  {F : TypeAPacket.Linear.Family L} {c : TypeAPacket.Linear.Segments F} {p : Flag b k}
  (H : Bundle b r f k c p)

include H in
theorem linear : BadModel (TypeAPacket.verified D) k.orbit c.problem :=
  ⟨Or.inr (c.checked H.filtration H.families H.cartans),H.rows,H.field⟩

def label (x : c.problem.model.U × residual b r k) : M.A :=
  (M.atlas k.s k.z).label (H.smooth x)

theorem valid (x : c.problem.model.U × residual b r k) : H.label x ∈ M.valid k.s k.z :=
  (M.atlas k.s k.z).valid (H.smooth x)

def identifies (x : c.problem.model.U × residual b r k) :
    Action.Match (H.action x) (M.rep k.s k.z (H.label x)) :=
  (M.atlas k.s k.z).comparison (H.smooth x)

def data : SectionData (catalog b) (registration r) f k c.problem where
  bad := H.linear
  linear := c.family
  registered := Or.inr c.models
  P := p.P
  iso := p.iso
  dim := p.dim.trans (congrArg List.sum H.rows.symm)
  ind := H.label
  cw := H.valid
  sections x := (H.sections x).transfer (TypeAPacket.inverse (H.identifies x))

end Bundle

end BMSZ.Theory.MixedParameter
