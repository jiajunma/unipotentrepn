import CombUnipotent.Orbit.Eigenflag.PowerComparison
import Mathlib.RingTheory.AdicCompletion.Completeness

/-! # Truncating the adic completion at every order -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {A B : Type*} [CommRing A] [CommRing B]
  {f : A →+* B} {I : Ideal A} {n m : ℕ}

/-- The nth truncation vanishes exactly on the nth power
of the extended ideal when the original ideal is finitely generated. -/
theorem completion_zero (h : I.FG) (n : ℕ) (b : AdicCompletion I A) :
    b ∈ (I.map (algebraMap A (AdicCompletion I A)))^n ↔ evalₐ I n b = 0 := by
  have e : (I^n • ⊤ : Ideal A) = I^n := by rw [Ideal.smul_eq_mul,Ideal.mul_top]
  have hk := pow_smul_top_eq_ker_eval (M := A) (n := n) h
  conv_lhs at hk => rw [Ideal.smul_top_eq_map,Ideal.map_pow]
  have h' : b ∈ (I.map (algebraMap A (AdicCompletion I A)))^n ↔ eval I A n b = 0 :=
    SetLike.ext_iff.mp hk b
  rw [h']
  constructor
  · intro he
    rw [← factor_eval_eq_evalₐ I b e.le,he,_root_.map_zero]
  · intro he
    rw [← factor_evalₐ_eq_eval I b e.ge,he,_root_.map_zero]

theorem completion_powers (h : I.FG) :
    agrees_mod_powers I (algebraMap A (AdicCompletion I A)) := by
  constructor
  · intro n a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← evalₐ_of]
    exact (completion_zero h n _).mp ha
  · intro n y
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (evalₐ I n b)
    refine ⟨a,Ideal.Quotient.eq.mpr ((completion_zero h n _).mpr ?_)⟩
    rw [map_sub,AdicCompletion.algebraMap_apply,evalₐ_of,sub_eq_zero]
    exact ha

end BMSZ.Orbit.Eigenflag
