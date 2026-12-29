import CombUnipotent.Orbit.Eigenflag.CompletionMaps

/-! # The comparison with a complete target algebra -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {A B : Type*} [CommRing A] [CommRing B]
  {f : A →+* B} {I : Ideal A} {n m : ℕ}

theorem agrees_mod_powers.completion (h : agrees_mod_powers I f) :
    ∃ e : AdicCompletion I A ≃+* AdicCompletion (I.map f) B,
      ∀ a, e (of I A a) = of (I.map f) B (f a) := by
  choose u hu using h.equivalence
  have hc : ∀ {m n} (h : m ≤ n) a, Ideal.Quotient.factorPow (I.map f) h (u n a) =
      u m (Ideal.Quotient.factorPow I h a) := by
    intro m n h a
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hu]
    exact (hu m x).symm
  obtain ⟨e,he⟩ := compatible_equiv u hc
  refine ⟨e,fun a ↦ ext_evalₐ fun n ↦ ?_⟩
  rw [he,evalₐ_of,evalₐ_of,hu]

theorem agrees_mod_powers.complete_equiv (h : agrees_mod_powers I f)
    [IsAdicComplete (I.map f) B] :
    ∃ e : AdicCompletion I A ≃+* B, ∀ a, e (of I A a) = f a := by
  obtain ⟨e,he⟩ := h.completion
  refine ⟨e.trans (ofAlgEquiv (I.map f)).symm.toRingEquiv,fun a ↦ ?_⟩
  rw [RingEquiv.trans_apply,he]
  exact ofAlgEquiv_symm_of _ _

/-- A complete algebra with all of the right truncations
realizes the completion with its prescribed structure map. -/
theorem algebra_completion {K : Type*} [CommRing K] [Algebra K A] [Algebra K B]
    {u : A →ₐ[K] B} (h : agrees_mod_powers I u.toRingHom)
    [IsAdicComplete (I.map u.toRingHom) B] :
    ∃ e : AdicCompletion I A ≃ₐ[K] B, ∀ a, e (of I A a) = u a := by
  obtain ⟨e,he⟩ := h.complete_equiv
  have hc (k : K) : e (algebraMap K _ k) = algebraMap K B k := by
    rw [AdicCompletion.algebraMap_apply,he]
    exact u.commutes _
  have hs (k : K) (a : AdicCompletion I A) : e (k • a) = k • e a := by
    rw [Algebra.smul_def,map_mul,hc,Algebra.smul_def]
  exact ⟨{ e with map_smul' := hs },he⟩

end BMSZ.Orbit.Eigenflag
