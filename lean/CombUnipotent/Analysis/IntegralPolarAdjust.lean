import CombUnipotent.Analysis.IntegralPolarExtension

/-! # Isometric extension fixing the prescribed restriction -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f g : V →ₗ[ℂ] W}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

open Polynomial

theorem root_fixes {A : Module.End ℂ W} (ha : Function.Injective A) :
    ∃ q : ℂ[X], aeval A q * aeval A q = A ∧ ∀ x, A x = x → aeval A q x = x := by
  obtain ⟨p,hp,he⟩ := SquareRoot.remove_zero ha (minpoly.ne_zero (IsIntegral.of_finite ℂ A))
    (minpoly.aeval ℂ A)
  obtain ⟨q,hq⟩ := SquareRoot.complex (p := (X - 1)*p) (by simp [hp])
  have h := SquareRoot.eval_root (A := A) (by rw [map_mul,he,mul_zero]) hq
  have hh : q.eval 1 ^ 2 = 1 := by
    obtain ⟨r,hr⟩ := hq
    simpa [sub_eq_zero] using congrArg (Polynomial.eval 1) hr
  have hz : ∃ u : ℂ[X], aeval A u * aeval A u = A ∧ u.eval 1 = 1 := by
    rcases sq_eq_one_iff.mp hh with hs|hs
    · exact ⟨q,h,hs⟩
    exact ⟨-q,by rw [map_neg,neg_mul_neg,h],by rw [eval_neg,hs,neg_neg]⟩
  obtain ⟨u,hu,ho⟩ := hz
  refine ⟨u,hu,fun x hx ↦ ?_⟩
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul
    (show A x = (1:ℂ) • x from by rwa [one_smul]),ho,one_smul]

theorem ratio_grade (e : W ≃ₗ[ℂ] W) (he : ∀ x, D.S (e x) = e (D.S x)) (x : W) :
    D.S (Jordan.ratio D D e x) = Jordan.ratio D D e (D.S x) := by
  apply sub_eq_zero.mp
  apply D.nondegenerate.1
  intro y
  rw [map_sub,LinearMap.sub_apply,D.S_move,Jordan.ratio_apply,Jordan.ratio_apply,← he,
    ← he,D.S_move,sub_self]

theorem adjust (e : W ≃ₗ[ℂ] W) (he : ∀ x, D.S (e x) = e (D.S x))
    (hf : ∀ x, e (f x) = g x) (ha : ∀ y, C.bilAdjoint D g (e y) = C.bilAdjoint D f y) :
    ∃ i ∈ D.complexK, ∀ x, i (f x) = g x := by
  have hr (x : V) : Jordan.ratio D D e (f x) = f x := by
    apply sub_eq_zero.mp
    apply D.nondegenerate.1
    intro y
    rw [map_sub,LinearMap.sub_apply,Jordan.ratio_apply,hf,← C.bilAdjoint_spec,ha,
      C.bilAdjoint_spec,sub_self]
  obtain ⟨q,hq,hf'⟩ := root_fixes (Jordan.ratio_injective D D e)
  let u := Jordan.correction hq
  have hg (x : W) : D.S (u x) = u (D.S x) := SquareRoot.eval_commute (ratio_grade e he) q x
  have hm (x : W) : D.S (u.symm x) = u.symm (D.S x) := by
    apply u.injective
    rw [← hg,u.apply_symm_apply,u.apply_symm_apply]
  refine ⟨u.symm.trans e,⟨?_,?_⟩,?_⟩
  · intro x y
    change D.B (e (u.symm x)) (e (u.symm y)) = _
    rw [← Jordan.correction_apply rfl hq]
    change D.B (u (u.symm x)) (u (u.symm y)) = _
    rw [u.apply_symm_apply,u.apply_symm_apply]
  · intro x
    change D.L (e (u.symm x)) = e (u.symm (D.L x))
    rw [D.L_eq_phase_S,D.L_eq_phase_S,he,hm,map_smul,map_smul]
  intro x
  have hh : u (f x) = f x := hf' _ (hr x)
  change e (u.symm (f x)) = g x
  rw [u.symm_apply_eq.mpr hh.symm,hf]

end BMSZ.ClassicalSpace.PolarOrbit
