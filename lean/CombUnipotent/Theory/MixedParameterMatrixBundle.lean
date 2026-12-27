import CombUnipotent.Theory.MixedParameterAtMatrix

/-! # The two chart positions and their common normalized induction family -/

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

namespace Flag
variable {b : Catalog D M} {k : Key} (p : Flag b k) (r : M.Registered D) (f : Key → Bool)

theorem smaller : Position (charts b r f) (b.stage (reducedParameter k p.fits))
    k.s (reduced k.xs k.s k.z) :=
  include_position b r f (b.position _ r)

theorem smaller_sign : p.iso.adapted.space.gradingSignature =
    (b.stage (reducedParameter k p.fits)).signs :=
  p.middle.trans (b.signs (reducedParameter k p.fits)).symm

abbrev models (c : TypeAPacket.Linear.Segments F) (rows : L.rows = bad k.xs k.s)
    (field : L.quaternionic = quaternionic k.s) (A : Integration (position b r f k) p.P)
    (Z : c.problem.model.U × residual b r k → Action (M.G k.s k.z)) :=
  AtMatrix (L := c.problem) (S := stage b k (f k)) (R := b.stage (reducedParameter k p.fits)) p.iso p.smaller_sign
    (field.trans (congrArg quaternionic (kind b k _).symm))
    (p.dim.trans (congrArg List.sum rows.symm))
    (model b k).cover (b.realForm (reducedParameter k p.fits)).cover c.family
    (position b r f k) (p.smaller r f) A
    (fun x ↦ Z (x.1,residual_classes b r f k x.2))

end Flag

/-- The supplied sections are normalized by a single Haar formula
on the native compact group for the whole family. -/
structure MatrixBundle (b : Catalog D M) (r : M.Registered D) (f : Key → Bool) (k : Key)
    (c : TypeAPacket.Linear.Segments F) (p : Flag b k) where
  rows : L.rows = bad k.xs k.s
  field : L.quaternionic = quaternionic k.s
  filtration : L.model.Filtration
  families : L.model.FamiliesA
  cartans : L.Cartans
  action : c.problem.model.U × residual b r k → Action (M.G k.s k.z)
  smooth : ∀ x, action x ∈ (M.atlas k.s k.z).cw
  integration : Flag.Integration (position b r f k) p.P
  models : p.models r f c rows field integration action

namespace MatrixBundle
open Verified
variable {D : LocalData} [LocalAssumptions D] {M : Models} {b : Catalog D M}
  {r : M.Registered D} {f : Key → Bool} {k : Key} {L : A.Linear}
  {F : TypeAPacket.Linear.Family L} {c : TypeAPacket.Linear.Segments F} {p : Flag b k}
  (H : MatrixBundle b r f k c p)

def bundle : Bundle b r f k c p where
  rows := H.rows
  field := H.field
  filtration := H.filtration
  families := H.families
  cartans := H.cartans
  action := H.action
  smooth := H.smooth
  sections x := by
    obtain ⟨i,y⟩ := x
    obtain ⟨j,rfl⟩ := (residual_classes b r f k).surjective y
    exact Flag.AtMatrix.atFlag H.models rfl (i,j)

end MatrixBundle

end BMSZ.Theory.MixedParameter
