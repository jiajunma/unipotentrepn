import CombUnipotent.Analysis.SharpFailure
import CombUnipotent.Analysis.PrincipalModelDual

/-! # Real powers of the AN half-modulus on the compact picture -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical

open BMSZ.Analysis.Positive Principal.Model
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  (D : Iwasawa dk) (s : ℝ)

def multiplier (g : G) := exp (s * Real.log (D.j g))

omit [IsTopologicalGroup G] in
theorem multiplier_pos (g : G) : 0 < multiplier D s g := exp_pos _

omit [IsTopologicalGroup G] in
theorem multiplier_cont : Continuous (multiplier D s) :=
  (continuous_const.mul (D.cont_j.log fun x ↦ (D.pos x).ne')).rexp

omit [IsTopologicalGroup G] in
theorem multiplier_mul (g h : G) :
    multiplier D s (g*h) = multiplier D s g * multiplier D s ((D.κ g:G)*h) := by
  rw [multiplier,multiplier,multiplier,D.j_mul,Real.log_mul (D.pos _).ne' (D.pos _).ne',
    mul_add,exp_add]

omit [IsTopologicalGroup G] in
theorem complementary (g : G) :
    multiplier D s g * multiplier D (2-s) g = D.j g ^ 2 := by
  rw [multiplier,multiplier,← exp_add,← add_mul,add_sub_cancel,two_mul,exp_add,
    Real.exp_log (D.pos _),sq]

def transform (g : G) (f : C(K,ℂ)) : C(K,ℂ) :=
  ⟨fun k ↦ (multiplier D s (k*g) : ℂ) * f (D.κ (k*g)),
    ((multiplier_cont D s).comp (continuous_subtypeVal.mul continuous_const)).ofReal.mul
      (f.continuous.comp (D.cont_κ.comp (continuous_subtypeVal.mul continuous_const)))⟩

theorem transform_apply (g : G) (f : C(K,ℂ)) (k : K) :
    transform D s g f k = (multiplier D s (k*g) : ℂ) * f (D.κ (k*g)) := rfl

theorem transform_one (f : C(K,ℂ)) : transform D s 1 f = f := by
  ext k
  simp only [transform_apply,mul_one,multiplier,D.jK,D.κK,Real.log_one,mul_zero,Real.exp_zero,
    Complex.ofReal_one,one_mul]

theorem transform_mul (g h : G) (f : C(K,ℂ)) :
    transform D s (g*h) f = transform D s g (transform D s h f) := by
  ext k
  rw [transform_apply,transform_apply,transform_apply,← mul_assoc,multiplier_mul _ _ _ h,
    D.κ_mul _ h,Complex.ofReal_mul,mul_assoc]

theorem transform_continuous (f : C(K,ℂ)) : Continuous fun g ↦ transform D s g f := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h : Continuous (fun p : G × K ↦ (p.2 : G) * p.1) :=
    (continuous_subtypeVal.comp continuous_snd).mul continuous_fst
  exact ((multiplier_cont D s).comp h).ofReal.mul (f.continuous.comp (D.cont_κ.comp h))

def action [CompactSpace K] : G →* (C(K,ℂ) →L[ℂ] C(K,ℂ)) where
  toFun g :=
    { toFun := transform D s g
      map_add' f h := ContinuousMap.ext fun k ↦ mul_add _ _ _
      map_smul' a f := ContinuousMap.ext fun k ↦ mul_left_comm _ a _
      cont := by
        apply ContinuousMap.continuous_of_continuous_uncurry
        have h : Continuous (fun p : C(K,ℂ) × K ↦ (p.2 : G) * g) :=
          (continuous_subtypeVal.comp continuous_snd).mul continuous_const
        exact ((multiplier_cont D s).comp h).ofReal.mul
          (continuous_fst.eval (D.cont_κ.comp h)) }
  map_one' := ContinuousLinearMap.ext (transform_one D s)
  map_mul' g h := ContinuousLinearMap.ext (transform_mul D s g h)

end BMSZ.Analysis.Sharp
