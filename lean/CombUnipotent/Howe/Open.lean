import CombUnipotent.Howe.Quotients

/-! # The forward graph for open joint quotients -/

noncomputable section
namespace BMSZ.Theory.GoodCoinvariant.Pair

open Analysis (CompletedTensor pureTensor)

/-- The open quotient part of duality, also meaningful for a target category
larger than the smooth finite-length category. -/
structure OpenHowe (P : Pair) : Prop where
  unique : ∀ {X Y Z}, X ∈ P.source.cw → X.Simple → Y ∈ P.target.cw → Y.Simple →
    Z ∈ P.target.cw → Z.Simple → P.OpenJoint X Y → P.OpenJoint X Z → Isomorphic Y Z
  one : ∀ {X Y}, X ∈ P.source.cw → X.Simple → Y ∈ P.target.cw → Y.Simple →
    ∀ f g : P.OpenJoint X Y, ∃ c : ℂ, g.map = c • f.map

variable {P : Pair}

theorem DegreeSpaces.openHowe (D : P.DegreeSpaces) : P.OpenHowe where
  unique := by
    intro X Y Z hx sx hy sy hz sz f g
    obtain ⟨e, he, _⟩ := f.compare D g hx sx hy sy hz sz
    exact ⟨e, he⟩
  one := fun hx sx hy sy f g ↦ f.proportional D g hx sx hy sy

theorem Howe.openHowe (h : P.Howe) : P.OpenHowe where
  unique := fun hx sx hy sy hz sz f g ↦
    h.target ⟨hx, sx, hy, sy, f.restrict, f.nonzero sy⟩
      ⟨hx, sx, hz, sz, g.restrict, g.nonzero sz⟩
  one := by
    intro X Y hx sx hy sy f g
    obtain ⟨c, he⟩ := h.multiplicity hx sx hy sy f.restrict g.restrict (f.nonzero sy)
    exact ⟨c, CompletedTensor.ext _ _ he⟩

end BMSZ.Theory.GoodCoinvariant.Pair
