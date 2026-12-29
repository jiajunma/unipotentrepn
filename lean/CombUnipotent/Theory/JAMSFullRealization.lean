import CombUnipotent.Theory.JAMSFullLifting
import CombUnipotent.Theory.JAMSFullGenerators
import CombUnipotent.Theory.JAMSFullSums
import CombUnipotent.Theory.JAMSGenerators

/-! # Finite sources cover the full enveloping algebra -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.AdjointSpace
open scoped ComplexOrder TensorProduct InnerProductSpace

theorem represented_all {f : Family} {n : ℕ} (u : f.U n) :
    represented starIsometry u := by
  have hu : u ∈ Algebra.adjoin ℂ (Set.range (ι ℂ : f.Lie n →ₗ⁅ℂ⁆ f.U n)) := by
    rw [generators f n]
    simp
  induction hu using Algebra.adjoin_induction with
  | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact represented_generator a
  | algebraMap c =>
      exact represented_scalar starIsometry c
  | add a b _ _ ha hb =>
      exact represented_add ha hb
  | mul a b _ _ ha hb =>
      exact represented_mul ha hb

end BMSZ.Theory.Paper.JAMS.Family
