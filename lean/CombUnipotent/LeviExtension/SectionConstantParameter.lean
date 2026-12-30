import CombUnipotent.LeviExtension.TotalCoefficient

/-! # The none coefficient at c = 1 is the target identity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S U X Ω : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup U] [Module ℂ U] [Module S U] [IsScalarTower ℂ S U]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}

/-- The none coefficient at c = 1 is the target identity. -/
theorem section_constant_parameter (u : G → S ⊗[ℂ] X) (d : S) :
    totalCoefficient u 1 d none = (1 : target u 1 d) := by
  apply Subtype.ext
  funext g
  rfl

end BMSZ.Theory.LeviExtension.Effective
