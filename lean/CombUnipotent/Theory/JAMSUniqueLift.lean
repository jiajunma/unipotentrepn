import CombUnipotent.Theory.JAMSActionLaws

/-! # Uniqueness of the lifted action from the intertwining equation -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem lift_unique {f : Family} {n : ℕ} (g : f.fullGroup n) (a : f.U n →ₐ[ℂ] f.U n) (h : ∀ x :
    f.Lie n, ∃ y : f.Lie n, y.val * g.val.val = g.val.val * x.val ∧ a (ι ℂ x) = ι ℂ y) :
    a = liftAction g := by
  apply enveloping_ext
  intro x
  obtain ⟨y, hy, hay⟩ := h x
  have hy' : y = onLie g x :=
    Subtype.ext (skew_intertwiner_unique g.val hy)
  rw [hay, hy', lift_gen]

end BMSZ.Theory.Paper.JAMS.Family
