import CombUnipotent.CountingProof.HOneFIndex
import CombUnipotent.CountingProof.HOnePQuotient
import CombUnipotent.CountingProof.HOnePIndex
import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- The quotient bijection realizes reverse inclusion on every pair of representatives. -/
theorem regular_family_quotient_order [Fintype W] [Fintype L] (d : Basis W ℂ (W → ℂ)) (S : Resolution W L) : ∃ e : Quotient (Setoid.ker (labelSpan d S)) ≃ Set.range (principalSpan d), ∀ a b : L, ConstituentOrder d (S.action a) (S.action b) ↔ (e (Quotient.mk _ b)).val ≤ (e (Quotient.mk _ a)).val := by
  obtain ⟨e, he⟩ := regular_family_quotient d S
  refine ⟨e, fun a b => ?_⟩
  rw [he b, he a]
  exact (labelSpan_le_iff d S a b).symm

end BMSZ.Counting.Hecke
