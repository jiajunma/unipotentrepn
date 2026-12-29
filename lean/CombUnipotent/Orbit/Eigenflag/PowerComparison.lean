import Mathlib.RingTheory.AdicCompletion.RingHom

/-! # The comparison at every finite adic order -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {A B : Type*} [CommRing A] [CommRing B]
  {f : A →+* B} {I : Ideal A} {n m : ℕ}

/-- A ring map identifies all quotients by corresponding
powers, expressed by contraction and lifting residue classes. -/
def agrees_mod_powers (I : Ideal A) (f : A →+* B) : Prop :=
  (∀ (n : ℕ) (a : A), f a ∈ I.map f ^ n → a ∈ I ^ n) ∧
  ∀ n : ℕ, Function.Surjective ((Ideal.Quotient.mk (I.map f ^ n)).comp f)

theorem agrees_mod_powers.equivalence (h : agrees_mod_powers I f) (n : ℕ) :
    ∃ e : (A ⧸ I^n) ≃+* (B ⧸ I.map f ^ n),
      ∀ a, e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a) := by
  let g := (Ideal.Quotient.mk (I.map f ^ n)).comp f
  have hg : ∀ a ∈ I^n, g a = 0 := by
    intro a ha
    rw [RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem,← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ ha
  let u := Ideal.Quotient.lift _ g hg
  have hi : Function.Injective u := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (h.1 n a (Ideal.Quotient.eq_zero_iff_mem.mp hx))
  have hs : Function.Surjective u := by
    intro y
    obtain ⟨a,rfl⟩ := h.2 n y
    exact ⟨Ideal.Quotient.mk _ a,rfl⟩
  exact ⟨RingEquiv.ofBijective u ⟨hi,hs⟩,fun _ ↦ rfl⟩

theorem completion_transition (I : Ideal A) (hmn : m ≤ n) (a : AdicCompletion I A) :
    Ideal.Quotient.factorPow I hmn (evalₐ I n a) = evalₐ I m a := by
  obtain ⟨x,rfl⟩ := mk_surjective I A a
  rw [evalₐ_mk,evalₐ_mk]
  exact Ideal.mk_eq_mk I hmn x

end BMSZ.Orbit.Eigenflag
