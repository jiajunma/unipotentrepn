import CombUnipotent.Theory.JAMSAugmentation
import CombUnipotent.Theory.JAMSLinearCentralKernel
import CombUnipotent.Theory.JAMSScalarKernel
import CombUnipotent.Theory.JAMSPacket

/-! # The single-row annihilator on the actual type A differential -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Orbit UniversalEnvelopingAlgebra TrivialWeight

/-- A single row, including the empty parameter at size zero, gives
precisely the augmentation test on a nonzero complex vector space. -/
theorem single_row_killed_iff {n : ℕ} {xs : DualPart} (hs : xs.sum = n)
    (hl : xs.length ≤ 1) {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (d : Family.linear.U n →ₐ[ℂ] Module.End ℂ V) :
    Family.Killed (linearValues xs) d ↔
      ∀ x : Family.linear.Lie n, d (ι ℂ x) = 0 := by
  apply killed_at_zero (ordered_weight_zero hs hl) (Family.linearChar n (linearValues xs))
  have ht : (linearValues xs).length = n := (SplitCenter.neutral_length xs).trans hs
  ext u
  constructor
  · intro hu
    exact ⟨⟨u, hu.1⟩, rfl, (Family.linear_kernel_character ht ⟨u, hu.1⟩).mp hu⟩
  · rintro ⟨z, rfl, hz⟩
    exact (Family.linear_kernel_character ht z).mpr hz

/-- The witness of the original special test already vanishes. -/
theorem single_row_differential {G : Type} [Group G] [TopologicalSpace G]
    {n : ℕ} {m : G → Mat n} {xs : DualPart} {X : Action G}
    (h : SpecialA m xs X) (hl : xs.length ≤ 1) :
    ∃ d : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V,
      Differentiates m X d ∧ ∀ x : Family.linear.Lie n, d (ι ℂ x) = 0 := by
  obtain ⟨hv, hs, d, _, hd, hk⟩ := h
  letI : Nontrivial X.V := hs.1
  exact ⟨d, hd, (single_row_killed_iff
    ((Counting.ComplexGroups.valid_A _ _).mp hv).2.2 hl d).mp hk⟩

end BMSZ.Theory.Paper.JAMS
