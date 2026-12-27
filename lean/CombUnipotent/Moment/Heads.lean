import CombUnipotent.Moment.Extract
import CombUnipotent.Orbit.SignedExistence

/-! # Homogeneous representatives for Jordan strings in the minus space -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Signed
open ClassicalSpace SYD

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

open Jordan

variable {T : Module.End ℂ V} {n : ℕ} {P : Submodule ℂ V}

theorem anti_pow (h : T ∈ C.p) (n : ℕ) (x : V) :
    (T^n) (C.S x) = (-1 : ℂ)^n • C.S ((T^n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' T,mul_apply_eq_comp,mul_apply_eq_comp,ih,map_smul,
      h.2,pow_succ,← smul_smul,neg_one_smul,neg_neg]

theorem stable_kernel (h : T ∈ C.p) (n : ℕ) {x : V} (hx : x ∈ ker (T^n)) :
    C.S x ∈ ker (T^n) := by
  rw [mem_ker,anti_pow C h,mem_ker.mp hx,map_zero,smul_zero]

theorem stable_lower (h : T ∈ C.p) (n : ℕ) {x : V} (hx : x ∈ lower T n) :
    C.S x ∈ lower T n := by
  change (T^n) (C.S x) ∈ level T (n+1)
  rw [anti_pow C h]
  apply Submodule.smul_mem
  constructor
  · change T (C.S ((T^n) x)) = 0
    have hx' : T ((T^n) x) = 0 := hx.1
    rw [← neg_eq_zero,← h.2,hx',map_zero]
  · exact stable_image C h _ hx.2

structure Homogeneous (T : Module.End ℂ V) (n : ℕ) (P : Submodule ℂ V) : Prop where
  odd : T ∈ C.p
  basis : Head T n P
  stable : ∀ x ∈ P, C.S x ∈ P

theorem heads (h : T ∈ C.p) (n : ℕ) : ∃ P, Homogeneous C T n P := by
  obtain ⟨r,hr,hi,hg⟩ := Space.retraction C.S_sq (lower T n)
    (fun _ ↦ stable_lower C h n)
  let P := ker r ⊓ ker (T^(n+1))
  refine ⟨P,h,⟨?_,?_⟩,?_⟩
  · rw [Submodule.disjoint_def]
    exact fun x hx hy ↦ (hi x hx).symm.trans (mem_ker.mp hy.1)
  · refine le_antisymm (sup_le (lower_le T n) inf_le_right) (fun x hx ↦ ?_)
    exact Submodule.mem_sup.mpr ⟨r x,hr x,x-r x,⟨mem_ker.mpr (by rw [map_sub,hi _ (hr _),
      sub_self]),Submodule.sub_mem _ hx (lower_le T n (hr _))⟩,add_sub_cancel _ _⟩
  · intro x hx
    exact ⟨mem_ker.mpr (by rw [← hg,mem_ker.mp hx.1,map_zero]),stable_kernel C h _ hx.2⟩

end Signed

end BMSZ.Moment
