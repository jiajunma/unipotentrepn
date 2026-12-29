import CombUnipotent.Analytic.UnitNeutralInvolution

/-! # The two central signs characterize even weights -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
open scoped Matrix.Norms.Operator

theorem matrix_even_sign {ι : Type*} [Fintype ι] [DecidableEq ι] {x e f : Matrix ι ι ℂ}
    (t : Triple x e f) :
    EvenWeights x ↔ neutralExp (unitData (Matrix ι ι ℂ)) x = 1 ∨ neutralExp (unitData (Matrix ι ι ℂ)) x = -1 := by
  let D := unitData (Matrix ι ι ℂ)
  change EvenWeights x ↔ neutralExp D x = 1 ∨ neutralExp D x = -1
  constructor
  · intro he
    have ha := fixed_of_even D (h := x) (neutral_span t) he
    refine matrix_central_involution ?_ (unit_neutral_square t)
    apply (unit_adjoint_center_test _).mpr
    intro v
    apply (fixed_unit_iff _ v).mp
    change D.adj (neutralExp D x) v = v
    rw [ha] <;> rfl
  · intro he
    apply even_of_fixed D
    apply adjoint_center D
    rcases he with h | h
    · rw [h]
      exact Subgroup.one_mem _
    · rw [h]
      exact matrix_central_negative

end BMSZ.Counting.Analytic
