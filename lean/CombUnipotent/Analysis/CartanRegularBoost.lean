import CombUnipotent.Analysis.CartanRegularProjection

/-!
# The split transformations from mutually orthogonal rows
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Regular.Directions

open RootDensity ClassicalSpace Module Conjugacy Real
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
    {n : ℕ} (D : Directions C n)

def part (u : Coord n) (i : Fin n) : End ℂ V :=
  ((exp (u i) : ℂ) - 1) • proj C (D.x i) +
    ((exp (-u i) : ℂ) - 1) • proj C (C.L (D.x i))

def boost (u : Coord n) : End ℂ V := LinearMap.id + ∑ i, D.part u i

theorem boost_apply (u : Coord n) (v : V) :
    D.boost u v = v + ∑ i, D.part u i v := by
  simp [boost,LinearMap.sum_apply]

theorem part_J (u : Coord n) (v : V) (i) : D.part u i (C.J v) = C.J (D.part u i v) := by
  simp only [part,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smulₛₗ,map_sub,
    Complex.conj_ofReal,map_one,proj_J]

theorem boost_J (u : Coord n) (v : V) : D.boost u (C.J v) = C.J (D.boost u v) := by
  rw [boost_apply,boost_apply,map_add,map_sum]
  simp_rw [D.part_J]

theorem part_L (u : Coord n) (v : V) (i) : D.part u i (C.L v) = C.L (D.part (-u) i v) := by
  simp only [part,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
    Pi.neg_apply,neg_neg]
  rw [proj_L C,proj_L' C,add_comm]

theorem boost_L (u : Coord n) (v : V) : D.boost u (C.L v) = C.L (D.boost (-u) v) := by
  rw [boost_apply,boost_apply,map_add,map_sum]
  simp_rw [D.part_L]

theorem boost_self (u : Coord n) : Symmetric C (D.boost u) := by
  intro v w
  have h (i) : C.h (D.part u i v) w = C.h v (D.part u i w) := by
    simp only [part,LinearMap.add_apply,LinearMap.smul_apply,hadd,hadd',hsmul,hsmul',
      map_sub,Complex.conj_ofReal,map_one,proj_sym C _ v w]
  rw [boost_apply,boost_apply,hadd,hadd']
  congr 1
  unfold ClassicalSpace.h
  simp only [map_sum,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ h i

theorem boost_eigen (u : Coord n) (j) :
    D.boost u (D.x j) = (exp (u j) : ℂ) • D.x j := by
  rw [boost_apply,Finset.sum_eq_single j]
  · simp [part,proj_same,proj_other,sub_smul]
  · intro i _ hij
    simp [part,proj_same,proj_other,hij]
  · simp

theorem boost_proj (u : Coord n) (v : V) (i) :
    D.boost u (proj C (D.x i) v) = (exp (u i) : ℂ) • proj C (D.x i) v :=
  proj_eigen C _ _ _ (D.boost_eigen u i)
    (by rw [D.boost_J,D.boost_eigen,map_smulₛₗ,Complex.conj_ofReal]) v

theorem boost_proj_L (u : Coord n) (v : V) (i) :
    D.boost u (proj C (C.L (D.x i)) v) = (exp (-u i) : ℂ) • proj C (C.L (D.x i)) v := by
  have he : D.boost u (C.L (D.x i)) = (exp (-u i) : ℂ) • C.L (D.x i) := by
    rw [D.boost_L,D.boost_eigen,map_smul]
    rfl
  exact proj_eigen C _ _ _ he
    (by rw [D.boost_J,he,map_smulₛₗ,Complex.conj_ofReal]) v

theorem opposite_part (u : Coord n) (v : V) (i) :
    D.boost u (D.part (-u) i v) = -D.part u i v := by
  have h : (exp (u i) : ℂ) * exp (-u i) = 1 := by
    rw [← Complex.ofReal_mul,← exp_add,add_neg_cancel,exp_zero,Complex.ofReal_one]
  have h₁ : ((exp (-u i) : ℂ) - 1) * exp (u i) = -((exp (u i) : ℂ) - 1) := by
    linear_combination h
  have h₂ : ((exp (u i) : ℂ) - 1) * exp (-u i) = -((exp (-u i) : ℂ) - 1) := by
    linear_combination h
  simp only [part,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,D.boost_proj,
    D.boost_proj_L,Pi.neg_apply,neg_neg,smul_smul,h₁,h₂,neg_smul,neg_add]

theorem cancel (u : Coord n) (v : V) : D.boost u (D.boost (-u) v) = v := by
  rw [D.boost_apply (-u),map_add,map_sum,D.boost_apply]
  simp_rw [D.opposite_part]
  rw [Finset.sum_neg_distrib,add_neg_cancel_right]

theorem isometry (u : Coord n) (x y : V) :
    C.B (D.boost u x) (D.boost u y) = C.B x y := by
  obtain ⟨v,rfl⟩ := L_surj C x
  obtain ⟨w,rfl⟩ := C.J_surjective y
  rw [D.boost_L,D.boost_J]
  change C.h (D.boost (-u) v) (D.boost u w) = C.h v w
  rw [← D.boost_self u,D.cancel]

def element (u : Coord n) : C.realGroup :=
  ⟨{ D.boost u with
       invFun := D.boost (-u)
       left_inv := fun v ↦ by
         change D.boost (-u) (D.boost u v) = v
         simpa only [neg_neg] using D.cancel (-u) v
       right_inv := D.cancel u },
    D.isometry u,fun v ↦ (D.boost_J u v).symm⟩

theorem element_inv (u : Coord n) :
    C.inverter * D.element u * C.inverter⁻¹ = (D.element u)⁻¹ := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change C.L (D.boost u x) = D.boost (-u) (C.L x)
  rw [D.boost_L,neg_neg]

end BMSZ.Analysis.Polar.Regular.Directions
