import CombUnipotent.LeviExtension.TotalFibreRelations
import CombUnipotent.LeviExtension.RelationPairRing
import CombUnipotent.LeviExtension.RelationPairMem
import CombUnipotent.LeviExtension.RelationPairInverse

/-! # The inverse parameter imposes no new relations -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S) (u₀ : Ω ⊗[ℂ] X) (c₀ : Ω)
    (M : Type) [AddCommGroup M] [Module Ω M] [Module (target u c d) M]
    [Module ℂ M] [IsScalarTower ℂ Ω M] [IsScalarTower ℂ (target u c d) M]

/-- The inverse parameter imposes no new relations. -/
theorem witt_inverse_parameter (d₀ : Ω) (hc : d * c = 1) (hc₀ : d₀ * c₀ = 1) :
    ((fun _ : G ↦ d), d₀) ∈ (relationPairRing (target u c d) (totalFibreRelations u c d u₀ c₀ M)) := by
  let b : target u c d := ⟨fun _ ↦ c, first_mem u c d⟩
  let v : target u c d := ⟨fun _ ↦ d, second_mem u c d⟩
  have hbv : b * v = 1 := by
    apply Subtype.ext
    funext g
    change c * d = 1
    rw [mul_comm c d, hc]
  have hb : relationPredicate (target u c d)
      (totalFibreRelations u c d u₀ c₀ M) (b.val, c₀) := by
    simpa [b, totalFibreRelations, totalCoefficient, totalValue] using
      (relation_pair_mem (B := target u c d) M
        (totalCoefficient u c d) (totalValue u₀ c₀) (none : Option (Dual ℂ X)))
  change relationPredicate (target u c d) (totalFibreRelations u c d u₀ c₀ M)
    ((fun _ : G ↦ d), d₀)
  simpa [v] using
    (relation_pair_inverse (P := totalFibreRelations u c d u₀ c₀ M)
      (b := b) (d := v) (z := c₀) (w := d₀) hb hbv hc₀)

end BMSZ.Theory.LeviExtension.Effective
