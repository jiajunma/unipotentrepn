import CombUnipotent.Orbit.Eigenflag.PowerComparison

/-! # Maps and identifications of inverse limits -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {A B : Type*} [CommRing A] [CommRing B]
  {f : A →+* B} {I : Ideal A} {n m : ℕ}

/-- Compatible ring maps on successive quotients act on
the adic completions. -/
theorem compatible_lift {J : Ideal B}
    (u : ∀ n : ℕ, A ⧸ I^n →+* B ⧸ J^n)
    (hu : ∀ {m n} (h : m ≤ n) a, Ideal.Quotient.factorPow J h (u n a) =
      u m (Ideal.Quotient.factorPow I h a)) :
    ∃ g : AdicCompletion I A →+* AdicCompletion J B,
      ∀ n a, evalₐ J n (g a) = u n (evalₐ I n a) := by
  let v (n : ℕ) := (u n).comp (evalₐ I n).toRingHom
  have hv : ∀ {m n} (h : m ≤ n), (Ideal.Quotient.factorPow J h).comp (v n) = v m := by
    intro m n h
    apply RingHom.ext
    intro a
    change Ideal.Quotient.factorPow J h (u n (evalₐ I n a)) = u m (evalₐ I m a)
    rw [hu h,completion_transition]
  exact ⟨liftRingHom J v hv,evalₐ_liftRingHom J v hv⟩

/-- Compatible identifications at each order determine an
identification on the entire inverse limit. -/
theorem compatible_equiv {J : Ideal B}
    (u : ∀ n : ℕ, A ⧸ I^n ≃+* B ⧸ J^n)
    (hu : ∀ {m n} (h : m ≤ n) a, Ideal.Quotient.factorPow J h (u n a) =
      u m (Ideal.Quotient.factorPow I h a)) :
    ∃ e : AdicCompletion I A ≃+* AdicCompletion J B,
      ∀ n a, evalₐ J n (e a) = u n (evalₐ I n a) := by
  obtain ⟨g,hg⟩ := compatible_lift (I := I) (J := J) (fun n ↦ (u n).toRingHom) hu
  have hi : ∀ {m n} (h : m ≤ n) b, Ideal.Quotient.factorPow I h ((u n).symm b) =
      (u m).symm (Ideal.Quotient.factorPow J h b) := by
    intro m n h b
    apply (u m).injective
    rw [← hu,(u n).apply_symm_apply,(u m).apply_symm_apply]
  obtain ⟨d,hd⟩ := compatible_lift (I := J) (J := I) (fun n ↦ (u n).symm.toRingHom) hi
  have hl : Function.LeftInverse d g := by
    intro a
    exact ext_evalₐ fun n ↦ by rw [hd,hg]; exact (u n).symm_apply_apply _
  have hr : Function.RightInverse d g := by
    intro b
    exact ext_evalₐ fun n ↦ by rw [hg,hd]; exact (u n).apply_symm_apply _
  exact ⟨RingEquiv.ofBijective g ⟨hl.injective,hr.surjective⟩,hg⟩

end BMSZ.Orbit.Eigenflag
