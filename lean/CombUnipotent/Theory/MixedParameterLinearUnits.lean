import CombUnipotent.Theory.MixedParameterLinearCompact

/-! # The compact subgroups inside the standard general linear groups -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Segment
open Matrix
variable (ι : Type) [DecidableEq ι] [Fintype ι] (R : Type) [DivisionRing R] [StarRing R]

def embed : _root_.unitary (Matrix ι ι R) →* GL ι R :=
  (_root_.unitary (Matrix ι ι R)).subtype.toHomUnits

theorem mem_range (g : GL ι R) : g ∈ (embed ι R).range ↔ star g.val = g.inv := by
  constructor
  · rintro ⟨x,rfl⟩
    rfl
  · intro h
    exact ⟨⟨g.val,⟨h.symm ▸ g.inv_val,h.symm ▸ g.val_inv⟩⟩,Units.ext rfl⟩

variable [TopologicalSpace R] [ContinuousStar R]

theorem embed_continuous : Continuous (embed ι R) :=
  Units.continuous_iff.mpr ⟨continuous_subtypeVal,continuous_subtypeVal.star⟩

theorem compact_range (h : IsCompact (_root_.unitary (Matrix ι ι R) : Set (Matrix ι ι R))) :
    CompactSpace (embed ι R).range := by
  have := isCompact_iff_compactSpace.mp h
  exact isCompact_iff_compactSpace.mp (isCompact_range (embed_continuous ι R))

end Segment

end BMSZ.Theory.MixedParameter
