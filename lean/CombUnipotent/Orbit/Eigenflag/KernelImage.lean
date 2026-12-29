import CombUnipotent.Orbit.Eigenflag.MinorEquations

/-! # The kernel condition from the first-order minors -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

open TrivSqZeroExt

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {n : ℕ} {M N : V →ₗ[ℂ] W}

omit [FiniteDimensional ℂ W] in
theorem coordinate_test {a : Fin n → W} (h : LinearIndependent ℂ a) :
    ∃ p : W →ₗ[ℂ] (Fin n → ℂ), ∀ i j, p (a j) i = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
  obtain ⟨p,hp⟩ := (Fintype.linearCombination ℂ a).exists_leftInverse_of_injective
    (ker_eq_bot.mpr h.fintypeLinearCombination_injective)
  refine ⟨p,fun i j ↦ ?_⟩
  have he : p (Fintype.linearCombination ℂ a (Pi.single j 1)) = Pi.single j 1 :=
    DFunLike.congr_fun hp _
  rw [Fintype.linearCombination_apply_single,one_smul] at he
  rw [he,Pi.single_apply,Matrix.one_apply]

omit [FiniteDimensional ℂ V] in
/-- At a point of rank r, the vanishing minors of order r+1
force the variation to map the kernel into the image. -/
theorem kernel_image (h : minor_equations M N (finrank ℂ (range M)))
    {v : V} (hv : M v = 0) : N v ∈ range M := by
  classical
  by_contra hn
  let r := finrank ℂ (range M)
  let u := Module.finBasis ℂ (range M)
  let a : Fin r → W := (range M).subtype ∘ u
  have hl : LinearIndependent ℂ a :=
    u.linearIndependent.map' _ (ker_eq_bot.mpr (range M).subtype_injective)
  have ha : Submodule.span ℂ (Set.range a) ≤ range M :=
    Submodule.span_le.mpr <| by rintro _ ⟨i,rfl⟩; exact (u i).prop
  obtain ⟨p,hp⟩ := coordinate_test (hl.finCons (x := N v) (fun e ↦ hn (ha e)))
  choose b hb using fun i ↦ (show ∃ x, M x = a i from (u i).prop)
  let c : Fin (r+1) → V := Fin.cons v b
  let X : Matrix (Fin (r+1)) (Fin (r+1)) (TrivSqZeroExt ℂ ℂ) :=
    Matrix.of fun i j ↦ ⟨p (M (c j)) i,p (N (c j)) i⟩
  refine det_one_velocity (n := r) X ?_ ?_ ?_ (h p c)
  · intro i
    change p (M (c 0)) i = 0
    simp [c,hv]
  · intro i
    change p (N (c 0)) i = _
    simpa only [c,Fin.cons_zero] using hp i 0
  · intro i j
    change p (M (c j.succ)) i = _
    simpa only [c,Fin.cons_succ,hb] using hp i j.succ

end BMSZ.Orbit.Eigenflag
