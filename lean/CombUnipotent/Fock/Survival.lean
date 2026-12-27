import CombUnipotent.Fock.Projective

/-! # Survival of all three corrected lifts under standard oscillator model inputs -/

noncomputable section

namespace BMSZ.UnitaryFock
open BMSZ.Theory LinearMap

namespace System
variable (M : System)

/-- Scalar characters at zero, the circle action on two variables,
and restriction to the common group via orthogonal direct sum.
No claim about the dimension of any theta lift occurs in this input. -/
structure StandardSum : Prop where
  zero : Nonempty (Cancel (M.ω circle zeroGroup)
    (M.rep zeroGroup (M.dual zeroGroup (M.seed true))))
  trivial : ∀ g x, (M.ω circle zeroGroup).act (g,1) x = x
  circleAction : Nonempty (CircleModel (M.ω middle circle))
  sum : ∃ P D : Action (M.G middle), Nontrivial P.V ∧ Nonempty (DualPair P D) ∧
    Nonempty (SumModel (M.ω upper middle) (M.ω middle circle) P D)

variable (hp : M.ProjectiveSteps) (hs : M.StandardSum)
include hp hs

theorem first_survives : Nontrivial (M.rep circle M.first).V ∧
    ∀ g v, (M.rep circle M.first).act g v = v := by
  obtain ⟨T,⟨U,hU⟩,hq⟩ := hp.first
  exact ⟨hs.zero.some.nonzero U hU hq,U.fixed hq hs.trivial⟩

theorem second_survives : Nontrivial (M.rep middle M.second).V := by
  obtain ⟨hn,ht⟩ := M.first_survives hp hs
  obtain ⟨T,⟨U,hU⟩,hq⟩ := hp.second
  exact (hs.circleAction.some.cancel hp.circleDual.some hn ht).some.nonzero U hU hq

theorem corrected_survives : Nontrivial (M.rep painting.group (M.run true painting)).V := by
  rw [four_groups.1,M.run_three]
  obtain ⟨P,D,hn,⟨E⟩,⟨S⟩⟩ := hs.sum
  obtain ⟨T,⟨U,hU⟩,hq⟩ := hp.third
  obtain ⟨R,⟨L,_⟩,hr⟩ := hp.second
  exact (S.quotient E hn).some.survival hp.middleDual.some U hU hq L hr
    (M.second_survives hp hs)

theorem distinct_runs (h : M.Printed) (hf : M.StandardFock) :
    M.run true painting ≠ M.run false painting := by
  intro he
  have hn := M.corrected_survives hp hs
  rw [he,groups.1] at hn
  have := M.printed_zero h hf
  exact (not_nontrivial _) hn

end System

end BMSZ.UnitaryFock
