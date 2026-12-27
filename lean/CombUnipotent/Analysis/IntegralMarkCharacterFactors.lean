import CombUnipotent.Analysis.IntegralMarkOrbitClassification

/-! # The full and graded determinants as products of the primitive determinants -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Characters
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}

open _root_.ILS
variable {p q r l : ℕ}

variable (hg : Central C x g) (hx : x ∈ C.p)

include hg in
theorem band_product (h : x^(n+r) = 0) (a : ℂ) :
    band C x g n a = ∏ j ∈ Finset.range r, row C x g (n+j) a := by
  induction r generalizing n with
  | zero =>
    rw [Finset.range_zero,Finset.prod_empty]
    exact trivial_band C g h a
  | succ r ih =>
    rw [hg.band_step,ih (n := n+1) (by rwa [show n+1+r = n+(r+1) by omega]),
      Finset.prod_range_succ',mul_comm,add_zero]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by rw [show n+1+j = n+(j+1) by omega]

include hg hx in
theorem sheet_product (h : x^(n+r) = 0) (ha : a*a = 1) :
    sheet C x g n a = ∏ j ∈ Finset.range r,
      row C x g (n+j) a ^ ((j+2)/2) * row C x g (n+j) (-a) ^ ((j+1)/2) := by
  induction r generalizing n a with
  | zero =>
    rw [Finset.range_zero,Finset.prod_empty]
    exact trivial_sheet C g h a
  | succ r ih =>
    have h' : x^(n+1+r) = 0 := by rwa [show n+1+r = n+(r+1) by omega]
    rw [hg.sheet_step hx n ha,hg.band_step,band_product hg h',ih h' (by simpa using ha),
      Finset.prod_range_succ',neg_neg,add_zero,show (0+2)/2 = 1 by rfl,show (0+1)/2 = 0 by rfl,pow_one,
      pow_zero,mul_one,mul_comm _ (row C x g n a),mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [show n+1+j = n+(j+1) by omega,show (j+1+2)/2 = (j+1)/2+1 by omega,pow_succ']
    ring

def exponent (p q n : ℕ) := p * ((n+2)/2) + q * ((n+1)/2)

def factor (C : ClassicalSpace V) (g : V ≃ₗ[ℂ] V) (p q : ℕ) :=
  gradeDet C g 1 ^ p * gradeDet C g (-1) ^ q

include hg hx in
theorem factor_product (h : x^l = 0) (p q : ℕ) :
    factor C g p q = ∏ n ∈ Finset.range l, row C x g n 1 ^ exponent p q n *
      row C x g n (-1) ^ exponent q p n := by
  have h' : x^(0+l) = 0 := by rwa [zero_add]
  rw [factor,← sheet_zero C x,← sheet_zero C x,sheet_product hg hx h' (by simp),
    sheet_product hg hx h' (by simp),← Finset.prod_pow,← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  rw [neg_neg,zero_add,mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
    exponent,exponent,pow_add,pow_add,Nat.mul_comm p _,Nat.mul_comm q _,Nat.mul_comm q _,
    Nat.mul_comm p _]
  ring

end BMSZ.ClassicalSpace.PolarOrbit.Characters
