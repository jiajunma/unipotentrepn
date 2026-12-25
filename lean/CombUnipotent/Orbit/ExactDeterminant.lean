import CombUnipotent.Orbit.FlagConjugacy

/-! # Determinants in a short exact sequence

The quotient action in a self-dual flag is supplied in inverse form.
No invariant splitting is needed.
-/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem det_upper (F : Module.End ℂ (V × W)) (A : Module.End ℂ V)
    (ha : ∀ x, F (x,0) = (A x,0)) :
    LinearMap.det F = LinearMap.det A * LinearMap.det ((snd ℂ V W) ∘ₗ F ∘ₗ inr ℂ V W) := by
  classical
  let b := Module.finBasis ℂ V
  let c := Module.finBasis ℂ W
  let B := (fst ℂ V W) ∘ₗ F ∘ₗ inr ℂ V W
  let D := (snd ℂ V W) ∘ₗ F ∘ₗ inr ℂ V W
  have hm : toMatrix (b.prod c) (b.prod c) F =
      Matrix.fromBlocks (toMatrix b b A) (toMatrix c b B) 0 (toMatrix c c D) := by
    ext (i|i) (j|j) <;>
      simp [toMatrix_apply,Basis.prod_apply,ha,B,D]
  rw [← det_toMatrix (b.prod c),hm,Matrix.det_fromBlocks_zero₂₁,det_toMatrix,det_toMatrix]

theorem det_exact {P : Submodule ℂ V} (π : V →ₗ[ℂ] W) (hs : Function.Surjective π)
    (hk : ker π = P) (f : Module.End ℂ V) (A : Module.End ℂ P) (B : Module.End ℂ W)
    (ha : ∀ x : P, f x = (A x).val) (hb : ∀ x, B (π (f x)) = π x) :
    LinearMap.det f * LinearMap.det B = LinearMap.det A := by
  obtain ⟨s,hs⟩ := π.exists_rightInverse_of_surjective (range_eq_top.mpr hs)
  have hπ (x : P) : π x = 0 := mem_ker.mp (hk.symm ▸ x.prop : x.val ∈ ker π)
  have hσ (w : W) : π (s w) = w := LinearMap.congr_fun hs w
  let e : (P × W) ≃ₗ[ℂ] V :=
    { toFun p := p.1.val + s p.2
      invFun v := (⟨v - s (π v),by rw [← hk,mem_ker,map_sub,hσ,sub_self]⟩,π v)
      map_add' := by intros; simp; abel
      map_smul' := by intros; simp [smul_add]
      left_inv := by rintro ⟨p,w⟩; simp [hπ,hσ]
      right_inv := by intro v; simp }
  let F := e.symm.toLinearMap ∘ₗ f ∘ₗ e.toLinearMap
  have he (x : P) : e (x,0) = x := by simp [e]
  have hF (x : P) : F (x,0) = (A x,0) := by
    change e.symm (f (e (x,0))) = _
    rw [he,ha,← he (A x),e.symm_apply_apply]
  let D := (snd ℂ P W) ∘ₗ F ∘ₗ inr ℂ P W
  have hD : B ∘ₗ D = LinearMap.id := by
    ext w
    change B (π (f (e (0,w)))) = w
    rw [hb]; simp [e,hσ]
  have heq : LinearMap.det F = LinearMap.det f := det_conj f e.symm
  rw [← heq,det_upper F A hF,mul_assoc,mul_comm _ (LinearMap.det B),← det_comp B D,hD,det_id,mul_one]

end BMSZ.Orbit
