import CombUnipotent.Theory.JAMSLinearEquivalence
import CombUnipotent.Symmetric.MarkedOrderedCartan

/-! # Generator and projected weight formulas for the change of model -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Cartan Module

theorem extendLie_gen {L M : Type} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M] (e : L
    ≃ₗ⁅ℂ⁆ M) (x : L) :
    extendLie e (ι ℂ x) = ι ℂ (e x) := by
  unfold extendLie
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

theorem linear_projected_coord {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (B : Basis (Fin n)
    ℂ V) (x : Family.linear.Lie n) (h : asEnd B x ∈ triangular B (Equiv.refl _)) (i : Fin n) :
    coordinate B i (projection B (Equiv.refl _) ⟨asEnd B x, h⟩) = x.val i i := by
  exact (end_projected_entry B (Equiv.refl _) ⟨asEnd B x, h⟩ i).trans (end_entry B x i i)

end BMSZ.Theory.Paper.JAMS.Family
