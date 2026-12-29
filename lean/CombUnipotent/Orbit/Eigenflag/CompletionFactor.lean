import CombUnipotent.Orbit.Eigenflag.ComaximalPowers

/-! # Components and compatible representatives in adic completions -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {A B : Type*} [CommRing A] [CommRing B]
  {f : A →+* B} {I : Ideal A} {n m : ℕ}

/-- Read the component for the larger ideal at every finite order. -/
theorem completion_factor {K : Ideal A} (h : I ≤ K) :
    ∃ f : AdicCompletion I A →+* AdicCompletion K A,
      ∀ n x, evalₐ K n (f x) =
        Ideal.Quotient.factor (Ideal.pow_right_mono h n) (evalₐ I n x) := by
  apply compatible_lift
  intro m n hmn a
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  rfl

/-- The representative chosen at a deeper order represents
the same element at every smaller order. -/
theorem eval_representative (hmn : m ≤ n) {x : AdicCompletion I A} {b : A}
    (h : Ideal.Quotient.mk (I^n) b = evalₐ I n x) :
    Ideal.Quotient.mk (I^m) b = evalₐ I m x := by
  rw [← completion_transition I hmn,← h]
  rfl

theorem completion_representative {b : ℕ → A}
    (h : ∀ m n, m ≤ n → b m - b n ∈ I ^ m) :
    ∃ x : AdicCompletion I A, ∀ n, evalₐ I n x = Ideal.Quotient.mk _ (b n) := by
  have hc : IsAdicCauchy I A b := by
    intro m n hm
    rw [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top]
    exact h m n hm
  exact ⟨mkₐ I ⟨b,hc⟩,fun n ↦ evalₐ_mkₐ I n _⟩

end BMSZ.Orbit.Eigenflag
