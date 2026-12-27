import CombUnipotent.Fock.CovariantPowers

/-! # The normalized Heisenberg operators and their common vacuum -/

noncomputable section

namespace BMSZ.UnitaryFock.Covariant
open Module LinearMap

variable {I J : Type}

def vec (w : Powers I J) : Poly I J := mon w.1 w.2

def vacuum (I J : Type) : Poly I J := vec 0

theorem vec_ext {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f g : Poly I J →ₗ[ℂ] V} (h : ∀ w, f (vec w) = g (vec w)) : f = g :=
  ext_mon fun x u ↦ h (x,u)

theorem vec_apply (w v : Powers I J) [Decidable (w = v)] :
    vec w v = if w = v then 1 else 0 := by
  classical
  simp [vec,mon,Finsupp.single_apply,eq_comm]

variable [DecidableEq I] [DecidableEq J]

def create (i : Site I J) : Module.End ℂ (Poly I J) :=
  onMonomials fun x u ↦ vec (inc i (x,u))

def annihilate (i : Site I J) : Module.End ℂ (Poly I J) :=
  onMonomials fun x u ↦ (degree (x,u) i : ℂ) • vec (dec i (x,u))

theorem create_vec (i : Site I J) (w : Powers I J) : create i (vec w) = vec (inc i w) := by
  unfold vec create
  rw [on_mon]
  rfl

theorem annihilate_vec (i : Site I J) (w : Powers I J) :
    annihilate i (vec w) = (degree w i : ℂ) • vec (dec i w) := by
  unfold vec annihilate
  rw [on_mon]
  rfl

theorem annihilate_vacuum (i : Site I J) : annihilate i (vacuum I J) = 0 := by
  rw [vacuum,annihilate_vec,degree_zero,Nat.cast_zero,zero_smul]

theorem number_vec (i : Site I J) (w : Powers I J) :
    create i (annihilate i (vec w)) = (degree w i : ℂ) • vec w := by
  rw [annihilate_vec,map_smul,create_vec]
  by_cases h : degree w i = 0
  · simp [h]
  · rw [inc_dec h]

/-- Canonical commutation relations in this polarization. -/
theorem ccr (i j : Site I J) (p : Poly I J) :
    annihilate i (create j p) = create j (annihilate i p) + if i = j then p else 0 := by
  have eq : annihilate i ∘ₗ create j = create j ∘ₗ annihilate i +
      (if i = j then LinearMap.id else 0) := by
    apply vec_ext
    intro w
    rw [LinearMap.add_apply,comp_apply,comp_apply]
    by_cases h : i = j
    · subst j
      rw [create_vec,annihilate_vec,dec_inc,number_vec]
      simp [inc,degree_adjust,add_smul]
    · rw [create_vec,annihilate_vec,annihilate_vec,map_smul,create_vec,
        show dec i (inc j w) = inc j (dec i w) from adjust_comm h _ _ _]
      simp [inc,degree_adjust,h,Ne.symm h]
  have ht := DFunLike.congr_fun eq p
  by_cases h : i = j <;> simpa [h] using ht

theorem number_coeff (i : Site I J) (v : Powers I J) (p : Poly I J) :
    create i (annihilate i p) v = degree v i * p v := by
  classical
  let ev : Poly I J →ₗ[ℂ] ℂ := FunLike.evalLinearMap ℂ (Poly I J) (β := fun _ ↦ ℂ) v
  have eq : ev ∘ₗ create i ∘ₗ annihilate i = (degree v i : ℂ) • ev := by
    apply vec_ext
    intro w
    change create i (annihilate i (vec w)) v = (degree v i : ℂ) * vec w v
    rw [number_vec,_root_.smul_apply,vec_apply]
    by_cases h : w = v <;> simp [h]
  exact DFunLike.congr_fun eq p

/-- This is deduced on the polynomial module and is independent of
any infinitesimal oscillator formula. -/
theorem vacuum_line {p : Poly I J} (h : ∀ i, annihilate i p = 0) :
    p = p 0 • vacuum I J := by
  classical
  ext w
  rw [_root_.smul_apply,vacuum,vec_apply]
  by_cases e : w = 0
  · simp [e]
  obtain ⟨i,hi⟩ : ∃ i, degree w i ≠ 0 := by
    by_contra! he
    exact e (degree_ext fun i ↦ (he i).trans (degree_zero _).symm)
  have hh := number_coeff i w p
  rw [h,map_zero,_root_.zero_apply] at hh
  have hp := (mul_eq_zero.mp hh.symm).resolve_left (Nat.cast_ne_zero.mpr hi)
  simp [hp,Ne.symm e]

end BMSZ.UnitaryFock.Covariant
