import CombUnipotent.Analysis.IntegralMarkOrbitMatch

/-! # Classification of graded nilpotents under the actual complex compact group -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem inverse_commute (i : V ≃ₗ[ℂ] W) (h : ∀ v, y (i v) = i (x v)) (w : W) :
    x (i.symm w) = i.symm (y w) := by
  apply i.injective
  rw [← h,i.apply_symm_apply,i.apply_symm_apply]

theorem isometry (hx : x ∈ C.p) (hy : y ∈ D.p) (hn : IsNilpotent x)
    (hn' : IsNilpotent y) (h : SameRows C D x y) (hd : C.d = D.d) (hε : C.ε = D.ε) :
    ∃ i : V ≃ₗ[ℂ] W, (∀ v, y (i v) = i (x v)) ∧ (∀ v, D.S (i v) = i (C.S v)) ∧
      ∀ v w, D.B (i v) (i w) = C.B v w := by
  obtain ⟨l,hl,hs⟩ := graded_equiv hx hy hn hn' h
  have hS (v : V) : C.S (ratio C D l v) = ratio C D l (C.S v) := by
    apply sub_eq_zero.mp
    apply C.nondegenerate.1
    intro w
    rw [map_sub,LinearMap.sub_apply,C.S_move,ratio_apply,ratio_apply,← hs,← hs,
      D.S_move,hd,sub_self]
  obtain ⟨p,hp,_⟩ := root_fixes (ratio_injective C D l)
  let u := correction hp
  have hu (v : V) : x (u v) = u (x v) :=
    SquareRoot.eval_commute (ratio_commute hx.1 hy.1 hl) p v
  have hU (v : V) : C.S (u v) = u (C.S v) := SquareRoot.eval_commute hS p v
  refine ⟨u.symm.trans l,fun v ↦ ?_,fun v ↦ ?_,fun v w ↦ ?_⟩
  · change y (l (u.symm v)) = l (u.symm (x v))
    rw [hl,inverse_commute u hu]
  · change D.S (l (u.symm v)) = l (u.symm (C.S v))
    rw [hs,inverse_commute u hU]
  change D.B (l (u.symm v)) (l (u.symm w)) = C.B v w
  rw [← correction_apply hε hp]
  change C.B (u (u.symm v)) (u (u.symm w)) = _
  rw [u.apply_symm_apply,u.apply_symm_apply]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem kernel_map (i : V ≃ₗ[ℂ] W) (hi : ∀ v, y (i v) = i (x v))
    (hs : ∀ v, D.S (i v) = i (C.S v)) (n : ℕ) (a : ℂ) :
    (C.kernelEnd x n a).map i.toLinearMap = D.kernelEnd y n a := by
  ext w
  obtain ⟨v,rfl⟩ := i.surjective w
  have h (u : V) : (y^n) (i u) = i ((x^n) u) :=
    HalfFlag.intertwine_pow (f := i.toLinearMap) hi n u
  rw [Submodule.mem_map_equiv,D.mem_kernelEnd,C.mem_kernelEnd,LinearEquiv.symm_apply_apply,
    hi,hs,← map_smul,← map_zero i,i.injective.eq_iff,i.injective.eq_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨i u,h _⟩
  rintro ⟨z,hz⟩
  obtain ⟨u,rfl⟩ := i.surjective z
  exact ⟨u,i.injective ((h u).symm.trans hz)⟩

theorem same (i : V ≃ₗ[ℂ] W) (hi : ∀ v, y (i v) = i (x v))
    (hs : ∀ v, D.S (i v) = i (C.S v)) : SameRows C D x y := by
  intro n a _
  have h := D.kernelEndPiece_add_finrank y n a
  have h' := C.kernelEndPiece_add_finrank x n a
  have hu (m : ℕ) : finrank ℂ (D.kernelEnd y m a) = finrank ℂ (C.kernelEnd x m a) := by
    rw [← kernel_map i hi hs,i.finrank_map_eq]
  rw [hu,hu] at h
  omega

theorem same_iff {z : Module.End ℂ V} (hx : x ∈ C.p) (hz : z ∈ C.p) (hn : IsNilpotent x)
    (hn' : IsNilpotent z) :
    SameRows C C x z ↔ ∃ i ∈ C.complexK, i.conj x = z := by
  constructor
  · intro h
    obtain ⟨i,hi,hs,hb⟩ := isometry hx hz hn hn' h rfl rfl
    refine ⟨i,C.mem_complexK.mpr ⟨hb,hs⟩,LinearMap.ext fun v ↦ ?_⟩
    change i (x (i.symm v)) = z v
    rw [← hi,i.apply_symm_apply]
  rintro ⟨i,hi,rfl⟩
  refine same i (fun v ↦ ?_) (C.mem_complexK.mp hi).2
  change i (x (i.symm (i v))) = _
  rw [i.symm_apply_apply]

end BMSZ.ClassicalSpace.PolarOrbit.Graded
