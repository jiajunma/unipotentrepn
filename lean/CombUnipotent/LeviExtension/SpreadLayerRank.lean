import CombUnipotent.LeviExtension.FreeLayerRanks
import CombUnipotent.LeviExtension.OrbitLayerFamily
import CombUnipotent.LeviExtension.OrbitLayerZero

/-! # Ranks of the global special layers on a component -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct

/-- The generic multiplicity of a single special layer over the specified component.
The scalar map to the component is kept explicit in the algebra structure. -/
def componentRank {A : Type} [CommRing A] (D : Type) [CommRing D] [IsDomain D]
    [Algebra A D] (M : Type) [AddCommGroup M] [Module A M]
    (t : A) (I : Ideal A) (i : ℕ) : ℕ :=
  finrank (FractionRing D)
    (FractionRing D ⊗[D] (D ⊗[A] (Layer (QuotSMulTop t M) I i)))

end BMSZ.Theory.LeviExtension.Effective
