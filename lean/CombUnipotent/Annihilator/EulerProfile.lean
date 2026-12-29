import CombUnipotent.Annihilator.TwistDiscrete
import CombUnipotent.Annihilator.RestrictedRank

/-! # The normalized character of a root complex on a weight string -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {I : Type} {Y : HighestLabels B I}
variable {a : R.simples} {r : RootLift a} {M : Fibre D.U}


namespace RootComplex
variable (C : RootComplex r Y M) (Z : Standards R Y)

include Z in
theorem rank_balance (h : B.DiscreteWeights M) (μ : B.Weight) :
    FiniteDimensional ℂ (B.spaceAt C.N μ) ∧
      finrank ℂ (B.spaceAt C.kernel (R.reflect a.val μ)) + finrank ℂ (B.spaceAt C.N μ) =
        finrank ℂ (B.spaceAt M μ) + finrank ℂ (B.spaceAt C.cokernel (R.reflect a.val μ)) := by
  have hs : FiniteDimensional ℂ (B.spaceAt (r.change M) (R.reflect a.val μ)) := by
    rw [r.change_space]
    exact h.2 μ
  have hx := WeightSequence.rank_weight (K := C.kernel) (M := r.change M) (N := r.change C.N)
    (C := C.cokernel) C.first C.data.loc C.last C.injective C.surjective C.left C.right
    C.pull (fun u x ↦ C.data.linear (r.twist u) x) (fun u x ↦ (C.push u x).symm)
    (r.change_basis h.1) (r.change_basis (r.localization_basis C.data C.onto h.1))
    (R.reflect a.val μ) hs ((C.cokernel_discrete Z h.1).2 _)
  rw [r.change_space,r.change_space] at hx
  exact hx

include Z in
theorem euler_value (h : B.DiscreteWeights M) (μ : B.Weight) :
    R.character Y C.euler (R.reflect a.val μ + a.val.val) =
      R.profile C.N μ - R.profile M μ := by
  rw [C.euler_character Z h.1,Pi.sub_apply]
  have hx := (C.rank_balance Z h (μ-R.rho)).2
  rw [WeightSequence.shift_rho] at hx
  unfold Flag.Roots.profile
  have he := congrArg (fun n : ℕ ↦ (n : ℂ)) hx
  simp only [Nat.cast_add] at he
  linear_combination -he

include Z in
theorem euler_difference (h : B.DiscreteWeights M) (μ : B.Weight) :
    R.difference [a.val] (R.character Y C.euler) (R.reflect a.val μ) =
      R.difference [a.val] (R.profile M) μ := by
  have hx := C.euler_value Z h (μ+a.val.val)
  rw [map_add,R.reflect_self,← sub_eq_add_neg,sub_add_cancel] at hx
  have hn : R.profile C.N (μ+a.val.val) = R.profile C.N μ := by
    unfold Flag.Roots.profile
    rw [add_sub_right_comm,r.localization_rank C.data C.onto]
  change R.character Y C.euler (R.reflect a.val μ) -
    R.character Y C.euler (R.reflect a.val μ + a.val.val) =
      R.profile M μ - R.profile M (μ+a.val.val)
  rw [hx,C.euler_value Z h,hn]
  abel

end RootComplex
end BMSZ.Counting.Continuation.AV
