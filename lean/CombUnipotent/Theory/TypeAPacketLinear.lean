import CombUnipotent.Theory.TypeAPacketMatch

/-! # The real and quaternionic (2.2) packets and Table 2.1 -/

noncomputable section

namespace BMSZ.Theory.TypeAPacket
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open scoped ComplexConjugate

open UnitaryLift

namespace Linear

abbrev Group (L : A.Linear) := GLUnitary.Group L.quaternionic L.rows
abbrev Paint (L : A.Linear) := A.Paint L.quaternionic (diagram L.rows L.sorted)

/-- The fixed representatives are indexed in the ambient smooth category.
The point evaluation uses a central character and an orbit bound. -/
structure Family (L : A.Linear) where
  R : Type
  /-- The complex defining dimension in both cases is the partition size. -/
  frame : Frame (Group L) L.rows.sum
  rep : R → Action (Group L)
  bound : Action (Group L) → Prop
  geometry : frame.Geometry (plain _) L.rows bound
  wall : WallReading L.model (frame.Point (plain _) L.rows bound rep)

namespace Family
variable {L : A.Linear} (F : Family L)

abbrev Packet := F.frame.Packet (plain _) L.rows F.rep

def paper : UnipotentPacket := F.frame.paper (plain _) L.rows F.rep

theorem member (a : F.R) :
    F.frame.Special (plain _) L.rows (F.rep a) ↔
      F.rep a ∈ F.frame.cw ∧ (F.rep a).Simple ∧ F.frame.Killed L.rows (F.rep a) := by
  refine ⟨fun h ↦ ⟨h.1.1,h.1.2.2,h.2⟩,?_⟩
  exact fun h ↦ ⟨⟨h.1,plain_genuine _,h.2.1⟩,h.2.2⟩

def classes (w : L.model.Witness) : L.model.U ≃ F.Packet :=
  WallReading.packet w F.wall F.geometry

def family (w : L.model.Witness) : GLUnitary.Family L where
  rep u := F.rep (F.classes w u).val

theorem acts (w : L.model.Witness) (u : L.model.U) :
    (F.family w).rep u = F.rep (F.wall.classes w u).val := rfl

variable {D : LocalData} [hUnitaryFair : Fact (LocalData.UnitaryFairOn D)]
  [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)]
  [hTopCells : Fact (LocalData.TopCellsOn D)] [hLands : Fact (LocalData.LandsOn D)]
  [hBarbasch : Fact (LocalData.BarbaschOn D)] (hL : A.Problem.linear L ∈ D.typeA)

omit hUnitaryFair hCharacterAction hPrimitive hClifford hRegularCharacters hFamilyOrder
  hGeometricCut hVogan hLinearModels hTopCells hLands hBarbasch in
include hL in
theorem count : Nat.card F.Packet = Nat.card (Paint L) :=
  (Nat.card_congr (F.classes (A.Linear.witness hL).some)).symm.trans (A.Linear.count_eq hL)

omit hUnitaryFair hCharacterAction hPrimitive hClifford hRegularCharacters hFamilyOrder
  hGeometricCut hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels hTopCells
  hLands hBarbasch in
include hL in
theorem table (w : L.model.Witness) (hF : F.family w ∈ D.linearFamilies L) :
    Table21 D (.generalLinear (F.family w)) (some (Nat.card (Paint L))) :=
  .linear _ hL hF

omit hUnitaryFair hCharacterAction hPrimitive hClifford hRegularCharacters hFamilyOrder
  hGeometricCut hTopCells hLands hBarbasch in
include hL in
theorem classification (w : L.model.Witness) (hF : F.family w ∈ D.linearFamilies L) :
    ∃ e : Paint L ≃ F.Packet, ∀ p,
      Nonempty (GLUnitary.FromCharacter (GLUnitary.parabolic L.quaternionic L.rows)
        (GLUnitary.inducing L.quaternionic p) (F.rep (e p).val)) := by
  let e := Equiv.ofBijective _ (A.Linear.thm_2_12 hL)
  exact ⟨e.trans (F.classes w),fun p ↦ hLinearModels.out _ hF p⟩

omit hUnitaryFair hCharacterAction hPrimitive hClifford hRegularCharacters hFamilyOrder
  hGeometricCut hTopCells hLands hBarbasch in
include hL in
theorem count_and_form (w : L.model.Witness) (hF : F.family w ∈ D.linearFamilies L) :
    some (Nat.card (Paint L)) = some (Nat.card F.paper.U) ∧
      ∀ a, Unitarizable (F.paper.rep a) := by
  refine ⟨congrArg some (F.count hL).symm,?_⟩
  intro a
  obtain ⟨u,rfl⟩ := (F.classes w).surjective a
  exact (F.family w).unitary hL hF u

end Family
end Linear

end BMSZ.Theory.TypeAPacket
