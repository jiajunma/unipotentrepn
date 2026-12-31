import CombUnipotent.Theory.GoodParameterPacket

/-! # The wall input for the six rows without a packet comparison -/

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

/-- A cutoff is sufficient if the ordinary connected translation
problem and, when needed, the Clifford problem have been registered
on its actual representatives. -/
def Wall : Prop :=
  ∃ cut, b.Geometry r k cut ∧ Problems D k (b.Point r k cut)

variable {b r}

omit hCharacterAction hPrimitive hClifford hRegularCharacters hFamilyOrder hGeometricCut in
theorem Wall.full (h : b.Wall r k)
    (a : SmoothCategory (M.representatives r.stable) (b.charts r)) :
    Full D ((b.charts r).Unip k.xs k.s k.z) k.xs k.s k.z := by
  obtain ⟨cut,g,p⟩ := h
  exact p.full (pointClasses r g a)

namespace Local
variable {p : Pairs M}
  {a : SmoothCategory (M.representatives r.stable) (b.charts r)}
  {d : Components (b.charts r) (M.representatives r.stable)}
  (l : b.Local r p a d) (h₀ : (M.tensors r.stable).ZeroSpace (b.charts r))
  (w : b.Wall r k)

include l h₀ w

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem evaluated : Paper.Row (b.scopeData r) (b.Special r k) (Construction.count k.xs k.s k.z) :=
  l.row k h₀ (w.full k a)

theorem labelled :
    ∃ e : Labels k.xs k.s k.z ≃ Paper.Classes (b.Special r k),
      (∀ t, let y := l.label k h₀ t
            (b.charts r).ac k.xs k.s k.z y = GoodPacket.prediction k.orbit k.z t ∧
              ∃ h : b.Special r k (M.rep k.s k.z y),
                e t = Quotient.mk (Paper.iso _) ⟨M.rep k.s k.z y,h⟩) ∧
      Construction.count? k.xs k.s k.z = some (Nat.card (Paper.Classes (b.Special r k))) ∧
      ∀ X, b.Special r k X → UnitaryLift.Unitarizable X :=
  l.classification k h₀ (w.full k a)

end Local

end Catalog

end BMSZ.Theory.GoodParameter
