import CombUnipotent.Theory.GoodParameterPaper

/-! # The labelling and the predicted cycles at the constructed parameter -/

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

namespace Local
variable {b r} {p : Pairs M}
  {a : SmoothCategory (M.representatives r.stable) (b.charts r)}
  {d : Components (b.charts r) (M.representatives r.stable)}
  (l : b.Local r p a d) (h₀ : (M.tensors r.stable).ZeroSpace (b.charts r))

def label (t : Labels k.xs k.s k.z) : M.A :=
  r.label (S := b.stage k) (s := k.s) (z := k.z) (C := b.charts r)
    a l.families l.scope h₀ k.orbit t

include l h₀

/-- The map in Theorem 3.16 consists of actual iterated oscillator
quotients. Its image lies in the class defined by (2.2), and the
prediction at every label is the cycle of that action. -/
theorem classification (f : Full D ((b.charts r).Unip k.xs k.s k.z) k.xs k.s k.z) :
    ∃ e : Labels k.xs k.s k.z ≃ Paper.Classes (b.Special r k),
      (∀ t, let y := l.label k h₀ t
            (b.charts r).ac k.xs k.s k.z y = GoodPacket.prediction k.orbit k.z t ∧
              ∃ h : b.Special r k (M.rep k.s k.z y),
                e t = Quotient.mk (Paper.iso _) ⟨M.rep k.s k.z y,h⟩) ∧
      Construction.count? k.xs k.s k.z = some (Nat.card (Paper.Classes (b.Special r k))) ∧
      ∀ X, b.Special r k X → UnitaryLift.Unitarizable X :=
  r.classification (S := b.stage k) (s := k.s) (z := k.z) (C := b.charts r)
    a l.families l.scope h₀ k.orbit f
    (P := b.point k (E := D))
    (u := b.position k r) (B := action (b.realForm k).F)
    (K := (b.point k (E := D)).left)
    (b.chart k (E := D) (b.position k r))
    (b.adjoint k (E := D))
    (b.maximal k (E := D))

end Local

end Catalog

end BMSZ.Theory.GoodParameter
