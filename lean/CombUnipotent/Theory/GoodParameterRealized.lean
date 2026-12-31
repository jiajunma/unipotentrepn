import CombUnipotent.Theory.GoodParameterComponents

/-! # The actual group data for the good-parity conclusion -/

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

namespace Catalog
variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)] {M : Models}
  (b : Catalog D M) (r : M.Registered) (k : Parameter)

/-- The group-theoretic data and the remaining geometric rows.
The characters, stages, full quotient and seed have all been fixed. -/
structure Realized : Prop where
  smooth : b.Categories
  pairs : Pairs M
  spaces : (M.tensors r.stable).ZeroSpace (b.charts r)
  rows : b.Local r pairs (category r smooth) (components r smooth)

namespace Realized
variable {b r} (v : b.Realized r)

omit hCharacterAction hPrimitive hClifford hRegularCharacters hFamilyOrder hGeometricCut in
/-- Earlier callers can supply a line on all zero pairs. The mixed
construction only uses pairs with both coordinates present in the catalog. -/
theorem ofZero (smooth : b.Categories) (pairs : Pairs M) (zero : Zero M)
    (rows : b.Local r pairs (category r smooth) (components r smooth)) :
    b.Realized r :=
  ⟨smooth,pairs,b.zeroSpace r zero,rows⟩

def label : Labels k.xs k.s k.z → M.A :=
  v.rows.label k v.spaces

include v

omit hClifford in
/-- Membership of each computed label in (2.2), before any use of
the enumeration theorem or a geometric cutoff at a translation wall. -/
theorem member (t : Labels k.xs k.s k.z) :
    b.Special r k (M.rep k.s k.z (v.label k t)) ∧
    UnitaryLift.Unitarizable (M.rep k.s k.z (v.label k t)) ∧
    (b.charts r).ac k.xs k.s k.z (v.label k t) = GoodPacket.prediction k.orbit k.z t := by
  have a := category r v.smooth
  obtain ⟨x,hy,_⟩ := v.rows.families.entry a v.rows.scope
    (r.tower r.stable) v.spaces k.orbit (b.ideal r k) t
  exact ⟨hy,x.unitary,x.cycle⟩

variable (w : b.Wall r k)
include w

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem row : Paper.Row (b.scopeData r) (b.Special r k) (Construction.count k.xs k.s k.z) :=
  v.rows.evaluated k v.spaces w

theorem classification :
    ∃ e : Labels k.xs k.s k.z ≃ Paper.Classes (b.Special r k),
      (∀ t, let y := v.label k t
            (b.charts r).ac k.xs k.s k.z y = GoodPacket.prediction k.orbit k.z t ∧
              ∃ h : b.Special r k (M.rep k.s k.z y),
                e t = Quotient.mk (Paper.iso _) ⟨M.rep k.s k.z y,h⟩) ∧
      Construction.count? k.xs k.s k.z = some (Nat.card (Paper.Classes (b.Special r k))) ∧
      ∀ X, b.Special r k X → UnitaryLift.Unitarizable X :=
  v.rows.labelled k v.spaces w

end Realized

end Catalog

end BMSZ.Theory.GoodParameter
