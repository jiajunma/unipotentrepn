import CombUnipotent.Fock.CovariantHeisenberg

/-! # The oscillator half trace forced by two rank-one symplectic directions -/

noncomputable section

namespace BMSZ.UnitaryFock.Covariant
open Module LinearMap

variable {I J : Type} [DecidableEq I] [DecidableEq J] {i : Site I J}

/-- Infinitesimal covariance for the two shears of a single symplectic
plane. No scalar part or vacuum eigenvalue is prescribed. -/
structure RankOne (i : Site I J) where
  p : Module.End ℂ (Poly I J)
  q : Module.End ℂ (Poly I J)
  p_create : ∀ j v, p (create j v) = create j (p v) + if j = i then annihilate i v else 0
  p_annihilate : ∀ j v, annihilate j (p v) = p (annihilate j v)
  q_create : ∀ j v, q (create j v) = create j (q v)
  q_annihilate : ∀ j v, annihilate j (q v) =
    q (annihilate j v) + if j = i then create i v else 0

namespace RankOne

variable (R : RankOne i)

def cartan : Module.End ℂ (Poly I J) := R.p ∘ₗ R.q - R.q ∘ₗ R.p

theorem cartan_apply (v) : R.cartan v = R.p (R.q v) - R.q (R.p v) := rfl

theorem p_vacuum : ∃ a : ℂ, R.p (vacuum I J) = a • vacuum I J := by
  refine ⟨_,vacuum_line ?_⟩
  intro j
  rw [R.p_annihilate,annihilate_vacuum,map_zero]

theorem q_vacuum : ∃ b : ℂ, R.q (vacuum I J) =
    (1 / 2 : ℂ) • create i (create i (vacuum I J)) + b • vacuum I J := by
  refine ⟨_,sub_eq_iff_eq_add'.mp (vacuum_line ?_)⟩
  intro j
  rw [map_sub,R.q_annihilate,annihilate_vacuum,map_zero,zero_add,map_smul,ccr,ccr,
    annihilate_vacuum,map_zero]
  by_cases h : j = i
  · simp only [h,ite_true,zero_add]
    module
  · simp [h]

theorem cartan_vacuum :
    R.cartan (vacuum I J) = (1 / 2 : ℂ) • vacuum I J := by
  obtain ⟨a,ha⟩ := R.p_vacuum
  obtain ⟨b,hb⟩ := R.q_vacuum
  rw [cartan_apply,ha,hb,map_smul R.q,hb,map_add R.p,map_smul R.p,map_smul R.p,
    R.p_create,R.p_create,ccr,annihilate_vacuum,ha]
  simp only [ite_true,map_zero,zero_add,add_zero,map_smul]
  module

theorem cartan_create (j : Site I J) (v : Poly I J) :
    R.cartan (create j v) = create j (R.cartan v) + if j = i then create i v else 0 := by
  rw [cartan_apply,cartan_apply,R.q_create,R.p_create,R.p_create,map_add,R.q_create,map_sub]
  by_cases h : j = i
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,R.q_annihilate,ite_eq_left rfl]
    abel
  · simp [h]

variable [Fintype I] [Fintype J]

/-- The scalar correction is uniquely determined, including its sign. -/
theorem cartan_vec (w : Powers I J) :
    R.cartan (vec w) = ((degree w i : ℂ) + 1 / 2) • vec w := by
  apply Covariant.induction (P := fun t ↦ R.cartan (vec t) = ((degree t i : ℂ) + 1 / 2) • vec t)
  · rw [degree_zero,Nat.cast_zero,zero_add]
    exact R.cartan_vacuum
  intro j t ht
  rw [← create_vec,cartan_create,ht,map_smul]
  by_cases h : j = i
  · subst j
    simp only [inc,degree_adjust,ite_true,Nat.cast_succ]
    module
  · simp [inc,degree_adjust,h]

theorem cartan_number :
    R.cartan = create i ∘ₗ annihilate i + (1 / 2 : ℂ) • LinearMap.id := by
  apply vec_ext
  intro w
  rw [cartan_vec,LinearMap.add_apply,comp_apply,number_vec,LinearMap.smul_apply,id_apply,
    add_smul]

end RankOne

end BMSZ.UnitaryFock.Covariant
