import CombUnipotent.Unitary.Read

/-! # Hermitian inertia under a surjective conjugate-linear map -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- A maximal definite frame pushes forward after conjugating its coordinates. -/
theorem index_le_anti (δ : ℝ) (f : V →ₗ⋆[ℂ] W) (he : ∀ x, Q.val x = R.val (f x)) :
    Q.index δ ⊤ ≤ R.index δ ⊤ := by
  obtain ⟨l,_,hp⟩ := (Q.frame_spec δ ⊤).1
  let K : (Fin (Q.index δ ⊤) → ℂ) ≃ₗ⋆[ℂ] (Fin (Q.index δ ⊤) → ℂ) := starLinearEquiv ℂ
  let g : (Fin (Q.index δ ⊤) → ℂ) →ₗ[ℂ] W := f.comp (l.comp K.toLinearMap)
  refine (R.frame_spec δ ⊤).2 ⟨g,fun _ ↦ trivial,fun z hz ↦ ?_⟩
  change 0 < δ * R.val (f (l (K z)))
  rw [← he]
  exact hp _ ((map_ne_zero_iff K K.injective).2 hz)

omit [FiniteDimensional ℂ W] in
theorem section_anti (f : V →ₗ⋆[ℂ] W) (hf : Function.Surjective f) :
    ∃ g : W →ₗ⋆[ℂ] V, ∀ y, f (g y) = y := by
  let e := (Module.finBasis ℂ V).equivFun
  let c : V ≃ₗ⋆[ℂ] V := (e.trans (starLinearEquiv ℂ)).trans e.symm
  let l : V →ₗ[ℂ] W := f.comp c.toLinearMap
  have hs : Function.Surjective l := hf.comp c.surjective
  obtain ⟨r,hr⟩ := l.exists_rightInverse_of_surjective (range_eq_top.mpr hs)
  exact ⟨c.toLinearMap.comp r,fun y ↦ LinearMap.congr_fun hr y⟩

theorem pull_anti (δ : ℝ) (f : V →ₗ⋆[ℂ] W) (hf : Function.Surjective f)
    (he : ∀ x, Q.val x = R.val (f x)) : Q.index δ ⊤ = R.index δ ⊤ := by
  obtain ⟨g,hg⟩ := section_anti f hf
  apply le_antisymm (index_le_anti δ f he) (index_le_anti δ g ?_)
  intro y
  rw [he,hg]

end BMSZ.TypeA.Induction
