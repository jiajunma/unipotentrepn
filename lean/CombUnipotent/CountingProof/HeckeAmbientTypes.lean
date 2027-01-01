import CombUnipotent.CountingProof.HeckeCosetModel
import CombUnipotent.CountingProof.HOneQRight
import CombUnipotent.CountingProof.HOneFMean
import CombUnipotent.CountingProof.HOneFSignOrder

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {H G C V Z : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]

/-- The right action on the actual component of the restricted ambient regular action. -/
def ambientRight [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G)
    (d : Basis H ℂ (H → ℂ)) (o : C × H) :
    Representation ℂ H (Component (ambientAction φ) (cosetBasis e d) o → ℂ) :=
  Wall.rhs (componentAction (ambientAction φ) (cosetBasis e d) o)

/-- The right multiplicity on one ambient component. -/
def ambientMultiplicity [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G)
    (d : Basis H ℂ (H → ℂ)) (o : C × H) (X : Representation ℂ H V) : ℕ :=
  finrank ℂ (X.IntertwiningMap (ambientRight φ e d o))

/-- The witness order for occurrences on actual ambient components. -/
def ambientOrder [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G)
    (d : Basis H ℂ (H → ℂ)) (X : Representation ℂ H V) (Y : Representation ℂ H Z) : Prop :=
  ∃ u v : C × H, ambientMultiplicity φ e d u X ≠ 0 ∧ ambientMultiplicity φ e d v Y ≠ 0 ∧
    Wall.both (Wall.lhs (ambientAction φ)) (Wall.rhs (ambientAction φ)) (cosetBasis e d) u v

end BMSZ.Counting.Hecke
