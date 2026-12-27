import CombUnipotent.Analysis.IntegralFockPackets
import CombUnipotent.Analysis.IntegralGradedAverages
import CombUnipotent.Analysis.HeisenbergInfinitesimal

/-! # Density of polynomial Gaussian vectors in the Schwartz topology -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Packets
open MeasureTheory Heisenberg Heisenberg.Kernel Heisenberg.Fourier Real Complex
open scoped SchwartzMap InnerProductSpace Classical

variable {l : ℕ} {S : Submodule ℂ (Model l)}
  (hg : Vacuum.vector l ∈ S)
  (hm : ∀ v u, u ∈ S → momentum v u ∈ S)

include hm in
theorem multiply (u : Model l) (hu : u ∈ S) (p : E l × E l) :
    ∃ v ∈ S, ∀ x, lift l v x = lift l u x * linear p x := by
  let c := (Real.sqrt 2 : ℂ) * I
  have hc : c ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne') I_ne_zero
  let d := (2*π : ℝ) * I
  refine ⟨c⁻¹ • (momentum (forget l p.1) u + d • momentum (forget l p.2) u),
    S.smul_mem _ (S.add_mem (hm _ _ hu) (S.smul_mem _ (hm _ _ hu))),fun x ↦ ?_⟩
  change c⁻¹ * (momentum (forget l p.1) u (forget l x) +
    d * momentum (forget l p.2) u (forget l x)) = u (forget l x) * linear p x
  rw [momentum_apply,momentum_apply,dot_inner,dot_inner,linear]
  apply mul_left_cancel₀ hc
  rw [← mul_assoc,mul_inv_cancel₀ hc,one_mul]
  unfold c d
  push_cast
  ring

include hg hm in
theorem powers (p : E l × E l) (n : ℕ) :
    ∃ v ∈ S, ∀ x, lift l v x = gaussian l x * linear p x ^ n := by
  induction n with
  | zero => exact ⟨_,hg,fun _ ↦ by rw [pow_zero,mul_one]; rfl⟩
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := ih
    obtain ⟨v,hv,hv'⟩ := multiply hm u hu p
    exact ⟨v,hv,fun x ↦ by rw [hv',he,pow_succ,mul_assoc]⟩

attribute [local instance] Heisenberg.Kernel.schwartz_poly

include hg hm in
theorem vanishing (L : Model l →L[ℂ] ℂ) (hL : ∀ v ∈ S, L v = 0) (u : Model l) :
    L u = 0 := by
  let T := L.comp (lift l).symm.toContinuousLinearMap
  have ht (p : E l × E l) : T (packet (gaussian l) p) = 0 := by
    have h : T (curve p 1) = 0 := by
      refine Cauchy.annihilate (D := fun x ↦ OpenCell.Kernel.point x)
        (f := gaussian l) (u := linear p) (fun x y he ↦ SchwartzMap.ext he)
        (curve_cont p) (curve_eval p) T ?_
      intro n
      obtain ⟨v,hv,he⟩ := powers hg hm p n
      refine ⟨lift l v,?_,he⟩
      change L ((lift l).symm (lift l v)) = 0
      rw [ContinuousLinearEquiv.symm_apply_apply,hL _ hv]
    rw [curve,rotate_one,map_smul,smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (Complex.exp_ne_zero _)
  have he := recover_linear (gaussian l) (lift l u) (gaussian_unit l) T
  simp only [ht,mul_zero,integral_zero] at he
  change L ((lift l).symm (lift l u)) = 0 at he
  rwa [ContinuousLinearEquiv.symm_apply_apply] at he

include hg hm in
theorem dense : Dense (S : Set (Model l)) := by
  have := separating_quotient S.isClosed_topologicalClosure
  intro x
  change x ∈ S.topologicalClosure
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  rw [map_zero]
  refine vanishing hg hm (L.comp S.topologicalClosure.mkQL) ?_ x
  exact fun y hy ↦ (congrArg L ((Submodule.Quotient.mk_eq_zero _).mpr
    (S.le_topologicalClosure hy))).trans (map_zero L)

theorem dense_range {U : Type*} [AddCommGroup U] [Module ℂ U] (φ : U →ₗ[ℂ] Model l)
    (hg : ∃ v, φ v = Vacuum.vector l) (hm : ∀ w v, ∃ v', φ v' = momentum w (φ v)) :
    DenseRange φ := by
  apply dense (S := φ.range) hg
  rintro w _ ⟨v,rfl⟩
  exact hm w v

end BMSZ.Analysis.SectionTen.Moment.Fock.Packets
