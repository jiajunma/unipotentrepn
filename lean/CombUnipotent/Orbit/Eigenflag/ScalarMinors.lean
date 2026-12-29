import CombUnipotent.Orbit.Eigenflag.GraphIncidence

/-! # All scalar minors and the closed power rank test -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

variable {r : (V ⧸ P) →ₗ[ℂ] V} {Q : Submodule ℂ V} {w : P →ₗ[ℂ] V ⧸ P}

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {n : ℕ} {M : V →ₗ[ℂ] W}

/-- Scalar minors with arbitrary source vectors and
target covectors. The index n means minors of order n+1. -/
def scalar_minors (M : V →ₗ[ℂ] W) (n : ℕ) : Prop :=
  ∀ (p : W →ₗ[ℂ] (Fin (n+1) → ℂ)) (b : Fin (n+1) → V),
    (Matrix.of fun i j ↦ p (M (b j)) i).det = 0

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem minor_coordinates {v : Fin n → W} (hv : LinearIndependent ℂ v) :
    ∃ p : W →ₗ[ℂ] (Fin n → ℂ), (Matrix.of fun i j ↦ p (v j) i) = 1 := by
  obtain ⟨q,hq⟩ := (Finsupp.linearCombination ℂ v).exists_leftInverse_of_injective
    (ker_eq_bot.mpr hv)
  have he (j : Fin n) : q (v j) = Finsupp.single j 1 := by
    simpa using DFunLike.congr_fun hq (Finsupp.single j 1)
  refine ⟨Finsupp.lcoeFun ∘ₗ q,?_⟩
  ext i j
  change q (v j) i = _
  rw [he,Finsupp.single_apply,Matrix.one_apply]

omit [FiniteDimensional ℂ V] in
theorem scalar_minors_iff : scalar_minors M n ↔ finrank ℂ (range M) ≤ n := by
  constructor
  · intro h
    by_contra! h0
    obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank
      (show n+1 ≤ finrank ℂ (range M) from h0)
    obtain ⟨p,hp⟩ := minor_coordinates (hv.map' (range M).subtype
      (ker_eq_bot.mpr (range M).subtype_injective))
    choose b hb using fun i ↦ (v i).prop
    have hz := h p b
    simp only [Function.comp_apply,Submodule.subtype_apply] at hp
    simp only [hb,hp,Matrix.det_one] at hz
    exact one_ne_zero hz
  · intro h p b
    by_contra hn
    have hl : LinearIndependent ℂ (fun j ↦ M.rangeRestrict (b j)) :=
      LinearIndependent.of_comp (p ∘ₗ (range M).subtype)
        (Matrix.linearIndependent_cols_of_det_ne_zero hn)
    have h' := hl.fintype_card_le_finrank
    rw [Fintype.card_fin] at h'
    omega

end BMSZ.Orbit.Eigenflag
