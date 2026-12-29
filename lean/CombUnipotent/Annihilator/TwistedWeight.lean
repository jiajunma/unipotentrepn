import CombUnipotent.Annihilator.WeightMultiplicity
import CombUnipotent.Annihilator.Twist
import CombUnipotent.Annihilator.RootAction

/-! # The untwisted weight of a twisted vector -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {I : Type} {Y : HighestLabels B I}
variable {a : R.simples} {r : RootLift a} {M : Fibre D.U}

namespace RootLift
variable (r : RootLift a)

def change (M : Fibre D.U) : Fibre D.U where
  V := M.V
  d := M.d.comp r.twist.toAlgHom

theorem change_action (M : Fibre D.U) (H : B.h) (x : M.V) :
    (r.change M).d (D.gen H.val) x =
      M.d (D.gen H.val) x - a.val.val H • M.d (D.gen (R.coroot a.val.val).val) x := by
  change M.d (r.twist (D.gen H.val)) x = _
  rw [r.lift,r.reflect,map_sub,map_smul,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply]

theorem change_space (M : Fibre D.U) (μ : B.Weight) :
    B.spaceAt (r.change M) (R.reflect a.val μ) = B.spaceAt M μ := by
  refine Submodule.ext fun (x : M.V) ↦ ?_
  constructor
  · intro hx H
    have he := hx (R.coroot a.val.val)
    erw [r.change_action M (R.coroot a.val.val) x,R.reflect_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      R.pair _ a.val.prop,smul_eq_mul] at he
    have hp : M.d (D.gen (R.coroot a.val.val).val) x = μ (R.coroot a.val.val) • x := by
      erw [two_smul,show ∀ z : ℂ, z - z * 2 = -z by intro; ring,neg_smul,
        show ∀ y : M.V, y - (y+y) = -y by intro; abel] at he
      exact neg_injective he
    have ht := hx H
    erw [r.change_action M H x,hp,R.reflect_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      smul_eq_mul,sub_smul,mul_comm,mul_smul,sub_left_inj] at ht
    exact ht
  intro hx H
  erw [r.change_action M H x,hx H,hx (R.coroot a.val.val),R.reflect_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,sub_smul,mul_comm,mul_smul] <;> rfl

theorem change_basis (h : B.WeightBasis M) : B.WeightBasis (r.change M) := by
  obtain ⟨ι,b,ω,hb⟩ := h
  refine ⟨ι,b,fun i ↦ R.reflect a.val (ω i),fun i ↦ ?_⟩
  rw [r.change_space]
  exact hb i

theorem down_iff (N : Fibre D.U) (hinj : Function.Injective (N.d (D.gen r.f)))
    (μ : B.Weight) (x : N.V) :
    N.d (D.gen r.f) x ∈ B.spaceAt N μ ↔ x ∈ B.spaceAt N (μ+a.val.val) := by
  constructor
  · intro hx H
    have h := hx H
    rw [Flag.Roots.root_action N r.root,LinearMap.neg_apply,neg_smul,← sub_eq_add_neg,
      sub_eq_iff_eq_add,← add_smul] at h
    apply hinj
    rw [map_smul,LinearMap.add_apply,h]
  intro hx H
  rw [Flag.Roots.root_action N r.root,hx H,LinearMap.neg_apply,neg_smul,map_smul,
    LinearMap.add_apply,add_smul,add_neg_cancel_right]

end RootLift
end BMSZ.Counting.Continuation.AV
