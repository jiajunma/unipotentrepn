import CombUnipotent.Cayley.Projection

/-! # A commutator commuting with a nilpotent raises its kernel filtration -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace Levi
open St

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {t : Normal C}
variable {X N A : Module.End ℂ V} {l i : ℕ}

theorem powers (hc : delta X X N = 0) (h : delta X X A = N) (i : ℕ) (x : V) :
    (X^(i+1)) (A x) = A ((X^(i+1)) x) + ((i:ℂ)+1) • N ((X^i) x) := by
  have step (y : V) : X (A y) = A (X y) + N y :=
    sub_eq_iff_eq_add'.mp (congrArg (fun f : Module.End ℂ V ↦ f y) h)
  induction i with
  | zero => simpa using step x
  | succ i ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,map_add,map_smul,step,delta_zero.mp hc]
    simp only [pow_succ',mul_apply_eq_comp,Nat.cast_succ]
    module

theorem raises_level (hc : delta X X N = 0) (hr : N ∈ range (delta X X))
    {x : V} (hx : x ∈ level X i) : N x ∈ level X (i+1) := by
  obtain ⟨A,hA⟩ := hr
  obtain ⟨hk,y,rfl⟩ := hx
  change X ((X^i) y) = 0 at hk
  refine ⟨mem_ker.mpr (by rw [delta_zero.mp hc,hk,map_zero]),((i:ℂ)+1)⁻¹ • A y,?_⟩
  have hn : (i:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  rw [map_smul,powers hc hA]
  have hz : (X^(i+1)) y = 0 := by rw [pow_succ',mul_apply_eq_comp,hk]
  rw [hz,map_zero,zero_add,inv_smul_smul₀ hn]

theorem kills_kernel (hc : delta X X N = 0) (hr : N ∈ range (delta X X))
    (hx : X ^ l = 0) {x : V} (hk : X x = 0) : (N^l) x = 0 := by
  have h (i : ℕ) : (N^i) x ∈ level X i := by
    induction i with
    | zero => rw [level_zero]; exact hk
    | succ i ih =>
      rw [pow_succ',mul_apply_eq_comp]
      exact raises_level hc hr ih
  have he : (N^l) x ∈ range (X^l) := (h l).2
  rwa [hx,range_zero,Submodule.mem_bot] at he

theorem kills_all (hc : delta X X N = 0) (hr : N ∈ range (delta X X))
    (hx : X ^ l = 0) (i : ℕ) {x : V} (hk : (X ^ i) x = 0) :
    (N^(l*i)) x = 0 := by
  have h (j : ℕ) (v : V) : X ((N^j) v) = (N^j) (X v) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,delta_zero.mp hc,ih]
  induction i generalizing x with
  | zero => rw [Nat.mul_zero,pow_zero]; exact hk
  | succ i ih =>
    rw [Nat.mul_succ,add_comm,pow_add,mul_apply_eq_comp]
    apply kills_kernel hc hr hx
    rw [h]
    apply ih
    rwa [pow_succ,mul_apply_eq_comp] at hk

theorem nilpotent (hc : delta X X N = 0) (hr : N ∈ range (delta X X))
    (hx : X ^ l = 0) : N ^ (l*l) = 0 :=
  LinearMap.ext fun x ↦ kills_all hc hr hx l (by rw [hx,LinearMap.zero_apply])

end Levi

end BMSZ.Cayley
