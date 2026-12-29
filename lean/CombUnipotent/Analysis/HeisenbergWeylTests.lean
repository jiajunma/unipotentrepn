import CombUnipotent.Analysis.HeisenbergWeylNonzero

/-!
# Extending Schwartz tests across the dense intertwiner

The averaging construction gives a continuous extension of every
Schwartz pairing to the ambient Fréchet representation. All these
functionals have the same growth exponent on displaced vectors.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Weyl
open Heisenberg.Fourier Kernel MeasureTheory Filter OpenCell.Frechet
open OpenCell.Kernel (wt wt_one wt_pos)
open scoped SchwartzMap NNReal

variable {l : ℕ} {F : Type*} [AddCommGroup F] [Module ℂ F] [UniformSpace F]

structure Comparison (P : Point l →* (F ≃L[ℂ] F)) where
  category : InCategory P
  T : Model l →L[ℂ] F
  dense : DenseRange T
  equivariant : ∀ a v, T (rho a v) = P a (T v)
  L : F →L[ℂ] ℂ
  unit : L (T (Vacuum.vector l)) = 1

variable [IsUniformAddGroup F] [PolynormableSpace ℂ F] [FirstCountableTopology F]
  [CompleteSpace F] [T2Space F] {P : Point l →* (F ≃L[ℂ] F)}

theorem comparison (h : InCategory P) : Nonempty (Comparison P) := by
  obtain ⟨T,hi,hd,ht⟩ := dense_intertwiner h
  let v := T (Vacuum.vector l)
  have hn : v ≠ 0 := (map_ne_zero_iff _ hi).mpr (vector_nonzero l)
  obtain ⟨L,hL⟩ : ∃ L : F →L[ℂ] ℂ, L v ≠ 0 := by
    by_contra! e
    exact hn (dual_ext fun L ↦ by rw [map_zero,e])
  refine ⟨h,T,hd,ht,(L v)⁻¹ • L,?_⟩
  exact inv_mul_cancel₀ hL

namespace Comparison
variable (R : Comparison P)

/-- Extension of the distribution given by pairing against a Schwartz vector. -/
def test (g : Model l) : F →L[ℂ] ℂ :=
  R.L.comp (operator R.category (lift l (bar g)) (gaussian l))

theorem test_image (g u : Model l) : R.test g (R.T u) = pairing u g := by
  let e := Vacuum.vector l
  change R.L (average R.category _ _ (R.T u)) = _
  have ht := rank_one_integral u g e (R.L.comp R.T)
  have he : (R.L.comp R.T) e = 1 := R.unit
  rw [he,mul_one] at ht
  rw [(applied _ _ _ _ _).2,ht]
  simp only [ContinuousLinearMap.comp_apply,R.equivariant]
  rfl

def coefficient (g : Model l) (x : Plane l) : F →L[ℂ] ℂ :=
  (R.test g).comp (P (displacement x)).symm.toContinuousLinearMap

theorem coefficient_image (g u : Model l) (x : Plane l) :
    R.coefficient g x (R.T u) = pairing u (rho (displacement x) g) := by
  let a := displacement x
  have hx : (P a).symm (R.T u) = R.T (rho a⁻¹ u) := by
    apply (P a).injective
    rw [ContinuousLinearEquiv.apply_symm_apply,← R.equivariant,← rho_mul,mul_inv_cancel,rho_one]
  change R.test g ((P a).symm (R.T u)) = _
  rw [hx,R.test_image,← rho_unitary a (rho a⁻¹ u),← rho_mul,mul_inv_cancel,rho_one]

theorem coefficient_phase (g : Model l) (x : Plane l) (v : F) :
    factor x (-x) * R.coefficient g x v = R.test g (P (displacement (-x)) v) := by
  have e : P (displacement (-x)) v = factor x (-x) • (P (displacement x)).symm v := by
    apply (P (displacement x)).injective
    rw [mul R.category,map_smul,ContinuousLinearEquiv.apply_symm_apply,add_neg_cancel,
      show displacement (0 : Plane l) = 1 by simp [displacement];rfl,map_one]
    rfl
  rw [e,map_smul]
  rfl

theorem coefficient_cont (g : Model l) (v : F) :
    Continuous (fun x ↦ R.coefficient g x v) := by
  have eq (x : Plane l) : R.coefficient g x v =
      (factor x (-x))⁻¹ * R.test g (P (displacement (-x)) v) := by
    rw [← R.coefficient_phase,inv_mul_cancel_left₀ (by
      exact norm_ne_zero_iff.mp (by rw [norm_factor];norm_num))]
  rw [funext eq]
  have hneg : Continuous (fun x : Plane l ↦ -x) := continuous_id.neg
  have hc : Continuous fun x : Plane l ↦ factor x (-x) := by
    have hh := OpenCell.Kernel.phase_continuous.comp (hneg.snd.prodMk
      (continuous_fst (X := E l) (Y := E l)).neg)
    exact hh
  have hi : Continuous (fun x : Plane l ↦ (factor x (-x))⁻¹) :=
    hc.inv₀ (fun x ↦ norm_ne_zero_iff.mp (by rw [norm_factor];norm_num))
  have hr := (R.test g).continuous.comp ((orbit_cont R.category v).comp hneg)
  exact hi.mul hr

theorem uniform_order :
    ∃ k : ℕ, ∀ (g : Model l) (v : F), ∃ C : ℝ, 0 ≤ C ∧
      ∀ x, ‖R.coefficient g x v‖ ≤ C * wt x ^ k := by
  obtain ⟨p,hp,he⟩ := estimate R.category _ (testNorm_continuous R.L)
  obtain ⟨k,q,_,hb⟩ := growth R.category p hp
  refine ⟨k,fun g v ↦ ?_⟩
  obtain ⟨r,_,hg⟩ := he (lift l (bar g))
  refine ⟨r (gaussian l) * q v,mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _),fun x ↦ ?_⟩
  have ht := congrArg norm (R.coefficient_phase g x v)
  rw [norm_mul,norm_factor,one_mul] at ht
  rw [ht]
  refine (hg (gaussian l) (P (displacement (-x)) v)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hb (-x) v) (apply_nonneg _ _)).trans_eq ?_
  simp only [wt,norm_neg]
  ring

end Comparison
end BMSZ.Analysis.Heisenberg.Weyl
