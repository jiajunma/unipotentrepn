import CombUnipotent.Howe.EvenSandwich

/-! # Simplicity of the algebra of even Weyl operators -/

noncomputable section
namespace BMSZ.Howe.CCR
open Module LinearMap
open scoped Classical

variable {E D : Type} [AddCommGroup E] [Module ℂ E] [Ring D] [Algebra ℂ D]
  {B : LinearMap.BilinForm ℂ E} (a : CCR B D)
  {S : Subalgebra ℂ D} {J : Submodule ℂ D} {v : D}
  (pair : ∀ x y, ∀ u ∈ S, a.gen x * u * a.gen y ∈ S)
  (hl : ∀ u ∈ S, ∀ w ∈ J, u*w ∈ J)
  (hr : ∀ w ∈ J, ∀ u ∈ S, w*u ∈ J)

variable [Nontrivial D] [FiniteDimensional ℂ E] (hB : B.Nondegenerate)

include hB in
theorem nonzero_direction {n : ℕ} (h : v ∈ a.piece (n+1)) (hu : v ∉ a.piece n) :
    ∃ z x, a.symbol (n+1) v z ≠ 0 ∧ B z x ≠ 0 := by
  have ht := mt (a.symbol_iff hB h).mp hu
  obtain ⟨z,hz⟩ := Function.ne_iff.mp ht
  change a.symbol _ v z ≠ 0 at hz
  have hn : z ≠ 0 := by
    rintro rfl
    apply hz
    change _ * readScalar D ((a.delta 0 ^ (n+1)) v) = 0
    rw [pow_succ',mul_apply_eq_comp,delta_apply,map_zero,zero_mul,mul_zero,sub_zero,
      map_zero,mul_zero]
  have hh := mt (hB.1 z) hn
  obtain ⟨x,hx⟩ := not_forall.mp hh
  exact ⟨z,x,hz,hx⟩

include pair hl hr hB

/-- Given an ideal in an algebra closed under a generator on either side,
square an odd multiple of an ideal element. Two commutators at a time
extract a nonzero scalar while staying in the ideal. -/
theorem even_simple (hs : J ≤ S.toSubmodule) (ha : S ≤ a.algebra) (hp : 1 ∉ J)
    (hv : v ∈ J) : v = 0 := by
  obtain ⟨n,hn⟩ := a.finite_degree (ha (hs hv))
  induction n with
  | zero =>
    obtain ⟨c,e⟩ := a.constant hn
    by_cases h : c = 0
    · simpa [h] using e.symm
    exact (hp ((J.smul_mem_iff h).mp (e.symm ▸ hv))).elim
  | succ n ih =>
    by_cases h : v ∈ a.piece n
    · exact ih h
    obtain ⟨z,x,hz,hx⟩ := a.nonzero_direction hB hn h
    have he := a.sandwiched_square pair hl hr hv (hs hv) x
    have hm := (a.sandwiched_power pair hl hr he z (n+1+1)).1
    obtain ⟨hw,ew⟩ := a.symbol_pow (a.product hn (a.letter x)) 2
    rw [a.evaluate hw,ew,a.symbol_mul hn (a.letter x),a.linear_symbol,
      Pi.pow_apply,Pi.mul_apply] at hm
    have e : ((n+1+1)*2).factorial ≠ 0 := (Nat.factorial_pos _).ne'
    have e' : (((n+1+1)*2).factorial : ℂ) ≠ 0 := by exact_mod_cast e
    exact (hp ((J.smul_mem_iff (mul_ne_zero e' (pow_ne_zero _ (mul_ne_zero hz hx)))).mp hm)).elim

end BMSZ.Howe.CCR
