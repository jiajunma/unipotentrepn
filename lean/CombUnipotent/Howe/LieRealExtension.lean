import CombUnipotent.Howe.TraceBrackets

/-!
# Complexification of the given real matrix algebra

The real form is defined by the original semilinear symmetry. The
extension applies to operators on arbitrary complex vector spaces.
-/

noncomputable section
namespace BMSZ.AC
open Module LinearMap Analysis.Polar.Lie Analysis.RootDensity
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped ComplexConjugate

variable {V X : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V}

def realMix (Q : ClassicalSpace V) : real Q × real Q →ₗ[ℝ] Q.g where
  toFun z := realInclusion Q z.1 + Complex.I • realInclusion Q z.2
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,smul_add,add_add_add_comm]
  map_smul' r x := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,smul_add,smul_comm Complex.I r]

theorem realMix_bijective (Q : ClassicalSpace V) : Function.Bijective (realMix Q) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y⟩ h
    have he : x.val + Complex.I • y.val = 0 := congrArg Subtype.val h
    have he' := congrArg Q.sigma he
    rw [sigma_add,Q.sigma_smul,(Q.sigma_eq_iff _).mpr x.prop.2,
      (Q.sigma_eq_iff _).mpr y.prop.2,Complex.conj_I,neg_smul,sigma_zero] at he'
    have hx : x.val = 0 := by
      have e := congrArg₂ (· + ·) he he'
      rw [add_add_add_comm,add_neg_cancel,add_zero,add_zero,← two_smul ℂ] at e
      exact (smul_eq_zero.mp e).resolve_left two_ne_zero
    rw [hx,zero_add] at he
    exact Prod.ext (Subtype.ext hx) (Subtype.ext ((smul_eq_zero.mp he).resolve_left Complex.I_ne_zero))
  · intro a
    let b : real Q := ⟨(2 : ℂ)⁻¹ • (a.val + Q.sigma a.val),
      Q.g.smul_mem _ (Q.g.add_mem a.prop (Q.sigma_mem_g a.prop)),by
        rw [← Q.sigma_eq_iff,Q.sigma_smul,sigma_add,Q.sigma_sq,add_comm]
        simp only [map_inv₀,map_ofNat]⟩
    let c : real Q := ⟨(2 : ℂ)⁻¹ • Complex.I • (Q.sigma a.val - a.val),
      Q.g.smul_mem _ (Q.g.smul_mem _ (Q.g.sub_mem (Q.sigma_mem_g a.prop) a.prop)),by
        rw [← Q.sigma_eq_iff,Q.sigma_smul,Q.sigma_smul,sigma_sub,Q.sigma_sq,Complex.conj_I,
          neg_smul,← smul_neg,neg_sub]
        simp only [map_inv₀,map_ofNat]⟩
    refine ⟨(b,c),Subtype.ext ?_⟩
    change (2 : ℂ)⁻¹ • (a.val + Q.sigma a.val) +
      Complex.I • (2 : ℂ)⁻¹ • Complex.I • (Q.sigma a.val - a.val) = a.val
    rw [smul_comm Complex.I (2 : ℂ)⁻¹,smul_smul Complex.I Complex.I,Complex.I_mul_I]
    module

def realCoordinates (Q : ClassicalSpace V) : Q.g ≃ₗ[ℝ] real Q × real Q :=
  (LinearEquiv.ofBijective (realMix Q) (realMix_bijective Q)).symm

theorem real_split (a : Q.g) :
    ∃ x y : real Q, a = realInclusion Q x + Complex.I • realInclusion Q y := by
  obtain ⟨⟨x,y⟩,h⟩ := (realMix_bijective Q).2 a
  exact ⟨x,y,h.symm⟩

variable (D : real Q →ₗ[ℝ] X)

def mixAction : Q.g →ₗ[ℝ] X where
  toFun a := D (realCoordinates Q a).1 + Complex.I • D (realCoordinates Q a).2
  map_add' x y := by
    simp only [map_add,Prod.fst_add,Prod.snd_add,smul_add]
    exact add_add_add_comm _ _ _ _
  map_smul' r x := by
    simp only [map_smul,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,smul_add,smul_comm Complex.I r]

theorem mixAction_apply (x y : real Q) :
    mixAction D (realInclusion Q x + Complex.I • realInclusion Q y) =
      D x + Complex.I • D y := by
  change D ((realCoordinates Q) ((realCoordinates Q).symm (x,y))).1 +
      Complex.I • D ((realCoordinates Q) ((realCoordinates Q).symm (x,y))).2 = _
  rw [LinearEquiv.apply_symm_apply]

theorem mixAction_I (a : Q.g) :
    mixAction D (Complex.I • a) = Complex.I • mixAction D a := by
  obtain ⟨x,y,rfl⟩ := real_split a
  rw [mixAction_apply,smul_add,smul_smul,Complex.I_mul_I,neg_one_smul,add_comm,
    ← map_neg (realInclusion Q),mixAction_apply,map_neg,smul_add,smul_smul,Complex.I_mul_I,
    neg_one_smul,add_comm]

def extendReal : Q.g →ₗ[ℂ] X where
  toFun := mixAction D
  map_add' := map_add _
  map_smul' z a := by
    change mixAction D (z • a) = z • mixAction D a
    rw [← Complex.re_add_im z,add_smul,add_smul,mul_smul,mul_smul,Complex.coe_smul,
      Complex.coe_smul,Complex.coe_smul,Complex.coe_smul,map_add,map_smul,map_smul,mixAction_I]

theorem extendReal_apply (x : real Q) : extendReal D (realInclusion Q x) = D x := by
  change mixAction D (realInclusion Q x) = D x
  simpa only [map_zero,smul_zero,add_zero] using mixAction_apply D x 0

end BMSZ.AC
