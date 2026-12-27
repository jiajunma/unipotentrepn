import CombUnipotent.Fock.CovariantPolar

/-! # The Heisenberg action in the polynomial realization -/

noncomputable section

namespace BMSZ.UnitaryFock.Covariant
open Module LinearMap

abbrev Space (I J : Type) := Site I J → Plane

variable {I J : Type}

def omega [Fintype I] [Fintype J] (v w : Space I J) : ℂ := ∑ i, det (v i) (w i)

variable [DecidableEq I] [DecidableEq J]

theorem create_swap (i j : Site I J) (p : Poly I J) :
    create i (create j p) = create j (create i p) := by
  have eq : create i ∘ₗ create j = create j ∘ₗ create i := by
    apply vec_ext
    intro w
    simp only [comp_apply,create_vec]
    by_cases h : i = j
    · rw [h]
    exact congrArg vec (adjust_comm h _ _ _)
  exact DFunLike.congr_fun eq p

theorem annihilate_swap (i j : Site I J) (p : Poly I J) :
    annihilate i (annihilate j p) = annihilate j (annihilate i p) := by
  have eq : annihilate i ∘ₗ annihilate j = annihilate j ∘ₗ annihilate i := by
    apply vec_ext
    intro w
    simp only [comp_apply,annihilate_vec,map_smul]
    by_cases h : i = j
    · rw [h]
    rw [show dec i (dec j w) = dec j (dec i w) from adjust_comm h _ _ _,smul_comm]
    simp [dec,degree_adjust,h,Ne.symm h]
  exact DFunLike.congr_fun eq p

def symbolAt (i : Site I J) (z : Plane) : Module.End ℂ (Poly I J) :=
  z.1 • create i - z.2 • annihilate i

theorem local_ccr (i j : Site I J) (v w : Plane) (p : Poly I J) :
    symbolAt i v (symbolAt j w p) - symbolAt j w (symbolAt i v p) =
      if i = j then det v w • p else 0 := by
  simp only [symbolAt,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,ccr]
  rw [create_swap i j,annihilate_swap i j]
  by_cases h : i = j
  · simp only [h,ite_true,det]
    module
  · simp only [ite_eq_right h,ite_eq_right (Ne.symm h),add_zero]
    module

variable [Fintype I] [Fintype J]

def symbol : Space I J →ₗ[ℂ] Module.End ℂ (Poly I J) where
  toFun v := ∑ i, symbolAt i (v i)
  map_add' v w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [symbolAt,add_smul]; abel
  map_smul' c v := by
    simp [symbolAt,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by module

theorem symbol_single (i : Site I J) (v : Plane) :
    symbol (Pi.single i v) = symbolAt i v := by
  simp only [symbol,LinearMap.coe_mk,AddHom.coe_mk]
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j h
    simp [h,symbolAt]
    exact sub_self (0 : Module.End ℂ (Poly I J))

theorem symbol_ccr (v w : Space I J) :
    symbol v * symbol w - symbol w * symbol v = omega v w • LinearMap.id := by
  apply LinearMap.ext
  intro p
  simp only [symbol,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sub_apply,LinearMap.smul_apply,
    mul_apply_eq_comp,LinearMap.sum_apply,map_sum,id_apply]
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_sub_distrib,local_ccr]
  simp [omega,Finset.sum_smul]

theorem omega_single (v : Space I J) (i : Site I J) (a : Plane) :
    omega v (Pi.single i a) = det (v i) a := by
  unfold omega
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j h
    simp [h,det]

theorem omega_nondegenerate {v : Space I J} (hv : ∀ w, omega v w = 0) : v = 0 := by
  funext i
  apply Prod.ext
  · simpa [omega_single,det] using hv (Pi.single i (0,1))
  · simpa [omega_single,det] using hv (Pi.single i (1,0))

end BMSZ.UnitaryFock.Covariant
