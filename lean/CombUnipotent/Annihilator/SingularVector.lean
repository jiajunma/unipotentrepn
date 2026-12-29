import CombUnipotent.Annihilator.LowerPower
import CombUnipotent.Annihilator.VermaInterval

/-! # Singular vectors and equality of central characters on integral walls -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


variable {ν : B.Weight} {M : Fibre D.U} {v : M.V}

/-- The vector can vanish in a quotient, but always satisfies all the
relations for the reflected parameter. -/
theorem reflected_relations (h : R.relations ν ≤ PBW.relations M v)
    (a : R.simples) (k : ℕ) (hk : ν (R.coroot a.val.val) = (k : ℂ) + 1) :
    R.relations (R.reflect a.val ν) ≤
      PBW.relations M (M.d (R.lower a.val ^ (k+1)) v) := by
  by_cases hv : v = 0
  · subst v
    intro u _
    change M.d u (M.d _ 0) = 0
    rw [map_zero,map_zero]
  obtain ⟨e,he,t⟩ := R.fixed_triple a.val
  have hr : R.relations (ν - R.rho + R.rho) ≤ PBW.relations M v := by
    rwa [sub_add_cancel]
  have hm : (ν-R.rho) (R.coroot a.val.val) = (k : ℂ) := by
    rw [LinearMap.sub_apply,R.simple_rho,hk,add_sub_cancel_right]
  have hu := R.lower_power_singular a he (R.negative_root a.val) t.lie_e_f hr hv k hm
  have hw := R.lower_power_weight a.val (R.negative_root a.val) (R.highest_weight h) k
  have hh := R.singular_relations hw hu
  rw [sub_right_comm,sub_add_cancel] at hh
  rw [R.reflect_apply,hk,lower,map_pow]
  exact hh

theorem singular_vector (a : R.simples) (k : ℕ) (hk : ν (R.coroot a.val.val) = (k : ℂ) + 1) :
    ∃ v : (R.presented ν).V, v ≠ 0 ∧
      R.relations (R.reflect a.val ν) ≤ PBW.relations (R.presented ν) v :=
  ⟨_,R.power_ne_zero (R.presented_kernel ν) a.val (k+1),
    R.reflected_relations (R.presented_kernel ν).ge a k hk⟩

theorem integral_reflection (c : Central R) (a : R.simples) (k : ℕ)
    (hk : ν (R.coroot a.val.val) = (k : ℂ) + 1) :
    c.χ ν = c.χ (R.reflect a.val ν) := by
  obtain ⟨x,hn,hr⟩ := R.singular_vector a k hk
  apply AlgHom.ext
  intro z
  apply smul_left_injective ℂ hn
  have he : (R.presented ν).d
      (z.val - algebraMap ℂ D.U (c.χ (R.reflect a.val ν) z)) x = 0 :=
    hr (c.on_verma _ _)
  rw [map_sub,LinearMap.sub_apply,AlgHom.commutes,sub_eq_zero] at he
  rw [R.canonical_eq ν c]
  exact (R.central_on_verma ν z x).symm.trans he

end Flag.Roots
end BMSZ.Counting.Continuation.AV
