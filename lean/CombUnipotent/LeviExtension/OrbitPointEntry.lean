import CombUnipotent.LeviExtension.IdentityIdeal

/-! # Matrix entry differences at the identity orbit point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} (s : Cover G Q) (a : End ℂ V)

/-- Subtract the value of a matrix entry at the distinguished point. -/
def orbitPointEntry (i : V × V) : orbitAlgebra s a :=
  (⟨entry s a i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ : orbitAlgebra s a) -
    algebraMap ℂ (orbitAlgebra s a) (entry s a i 1)

end BMSZ.Theory.LeviExtension.CompactBase
