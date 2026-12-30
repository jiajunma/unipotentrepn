import CombUnipotent.LeviExtension.PairedCoordinates
import CombUnipotent.LeviExtension.RelationPairValue
import CombUnipotent.LeviExtension.RelationPairRing

/-! # Extract the action of a specified coefficient from compatible coordinates -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    {A : Subalgebra ℂ (G → S)} {M : Type} [AddCommGroup M] [Module Ω M]
    [Module A M] [Module ℂ M] [IsScalarTower ℂ Ω M] [IsScalarTower ℂ A M]

/-- Extract the action of a specified coefficient from compatible coordinates. -/
theorem witt_paired_entry {P : Submodule Ω M}
    {u : G → S ⊗[ℂ] X} {u₀ : Ω ⊗[ℂ] X}
    (h : pairedCoordinates (relationPairRing A P) u u₀)
    (l : Dual ℂ X) (b : A) (hb : b.val = fun g ↦ read l (u g)) (m : M) :
    b • m - read l u₀ • m ∈ P := by
  have hp : relationPredicate A P (b.val, read l u₀) := by
    rw [hb]
    exact h l
  exact (relation_pair_value (B := A) (P := P) b (read l u₀)).mp hp m

end BMSZ.Theory.LeviExtension.Effective
