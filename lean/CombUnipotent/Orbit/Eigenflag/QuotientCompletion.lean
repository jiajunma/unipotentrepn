import CombUnipotent.Orbit.Eigenflag.CompleteTarget
import CombUnipotent.Orbit.Eigenflag.QuotientPowers
import CombUnipotent.Orbit.Eigenflag.QuotientComplete

/-! # Realizing the adic completion of a quotient by equations -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {A B : Type*} [CommRing A] [CommRing B]
  {f : A →+* B} {I : Ideal A} {n m : ℕ}

variable {K : Type*} [CommRing K] [Algebra K A] [Algebra K B]

/-- If B is a complete Noetherian model for the I-adic
completion of A, imposing equations before or after completion
gives canonically isomorphic algebras. -/
theorem quotient_completion [IsNoetherianRing B] {u : A →ₐ[K] B}
    (h : agrees_mod_powers I u.toRingHom)
    [IsAdicComplete (I.map u.toRingHom) B] (J : Ideal A) :
    ∃ e : AdicCompletion (I.map (Ideal.Quotient.mk J)) (A ⧸ J) ≃ₐ[K] B ⧸ J.map u.toRingHom,
      ∀ a, e (of _ _ (Ideal.Quotient.mk _ a)) = Ideal.Quotient.mk _ (u a) := by
  let r := (Ideal.Quotient.mkₐ K (J.map u.toRingHom)).comp u
  have hr : ∀ a ∈ J, r a = 0 :=
    fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem u.toRingHom ha)
  let g := Ideal.Quotient.liftₐ J r hr
  have hg : ∀ a, g.toRingHom (Ideal.Quotient.mk J a) =
      Ideal.Quotient.mk _ (u.toRingHom a) := fun _ ↦ rfl
  have : IsAdicComplete ((I.map (Ideal.Quotient.mk J)).map g.toRingHom) (B ⧸ J.map u.toRingHom) := by
    rw [map_quotient_ideal hg]
    exact quotient_complete _ _
  obtain ⟨e,he⟩ := algebra_completion (u := g) (h.quotient hg)
  exact ⟨e,fun a ↦ he (Ideal.Quotient.mk J a)⟩

end BMSZ.Orbit.Eigenflag
