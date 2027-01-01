import CombUnipotent.LeviExtension.InducedCThreeLeft
import CombUnipotent.LeviExtension.InducedInverseModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- The compact orbit span maps to the span of all left translates. -/
theorem invertedCompact_span (S : Sections D X Y) (y : Y.V) : Submodule.map (invertedCompact S) (Submodule.span ℂ (Set.range (fun k : K => Y.act (k : G) y))) = Submodule.span ℂ (Set.range (fun k : K => fun l : K => invertedCompact S y (k⁻¹ * l))) := by
  have hfun :
      (fun k : K => invertedCompact S (Y.act (k : G) y)) =
        (fun k : K => fun l : K => invertedCompact S y (k⁻¹ * l)) := by
    funext k l
    exact invertedCompact_translate S y k l
  have himage :
      invertedCompact S '' Set.range (fun k : K => Y.act (k : G) y) =
        Set.range (fun k : K => invertedCompact S (Y.act (k : G) y)) := by
    ext v
    constructor
    · rintro ⟨w, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨Y.act (k : G) y, ⟨k, rfl⟩, rfl⟩
  rw [Submodule.map_span, himage, hfun]

end BMSZ.Theory.LeviExtension
