import CombUnipotent.Analysis.IntegralFockGenerator
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Canonical commutation relations on the full Schwartz space -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
open Module Finset Symplectic Heisenberg Real
open scoped Classical InnerProductSpace
open Complex (I)

variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {C : ClassicalSpace E}

private theorem second (q p : Coord l) (u : Model l) (x : Coord l) :
    fderiv ℝ (position p u) x q = (√2:ℂ) * fderiv ℝ (fderiv ℝ u) x q p := by
  have hh := ((u.smooth 2).fderiv_right (m := 1) (by exact le_rfl)).differentiable one_ne_zero
  have dh := ((hh _).hasFDerivAt.comp_hasDerivAt 0 (ray x q 0)).clm_apply
    (hasDerivAt_const (0:ℝ) p)
  have e := along (position p u) x q 0
  simp only [position_apply] at e
  have h := e.unique (dh.const_mul (√2:ℂ))
  simpa only [zero_smul,add_zero,map_zero] using h

theorem first (q p : Coord l) (u : Model l) :
    position q (position p u) = position p (position q u) := by
  ext x
  rw [position_apply,position_apply,second,second,
    (u.smooth 2).contDiffAt.isSymmSndFDerivAt (by simp) q p]

theorem mixed (q p : Coord l) (u : Model l) :
    position q (momentum p u) = momentum p (position q u) + (2*I*(dot p q:ℂ)) • u := by
  ext x
  have h := ((((hasDerivAt_id' (0:ℝ)).mul_const (dot p q)).const_add (dot p x)).ofReal_comp.mul
    (along u x q 0)).const_mul ((√2:ℂ) * I)
  have he := along (momentum p u) x q 0
  simp only [momentum_apply,dot_add,dot_smul] at he
  have hh := he.unique h
  simp only [zero_smul,add_zero,one_mul,zero_mul] at hh
  change position q (momentum p u) x = momentum p (position q u) x + (2*I*(dot p q:ℂ))*u x
  rw [position_apply,hh,momentum_apply,position_apply]
  have hz : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  have hr : (√2:ℂ) * (√2:ℂ) = 2 := by exact_mod_cast hz
  linear_combination I * (dot p q:ℂ) * u x * hr

theorem last (q p : Coord l) (u : Model l) :
    momentum q (momentum p u) = momentum p (momentum q u) := by
  ext x
  simp only [momentum_apply]
  ring

theorem commutator (q p b d : Coord l) (u : Model l) :
    generator q p (generator b d u) - generator b d (generator q p u) =
      (2 * I * ((dot d q - dot p b:ℝ) : ℂ)) • u := by
  simp only [generator,add_apply,map_add,first q b,mixed q d,mixed b p,
    last p d,Complex.ofReal_sub,mul_sub,sub_smul]
  abel

theorem ccr (F : Adapted C l) (hd : C.d = -1) : Quantization.CCR C (op F) := by
  have ht (x y : Phase l) :
      op F (F.vec x) * op F (F.vec y) - op F (F.vec y) * op F (F.vec x) =
        (2*I*C.B (F.vec x) (F.vec y)) • (1 : Module.End ℂ (Model l)) := by
    rw [op_vec,op_vec,symp_vec F hd,symp_dot]
    apply LinearMap.ext
    intro u
    simp only [LinearMap.sub_apply,mul_apply_eq_comp,ContinuousLinearMap.coe_coe,LinearMap.smul_apply,
      one_apply_eq_self]
    exact commutator (Symplectic.point x 0).q (Symplectic.point x 0).p
      (Symplectic.point y 0).q (Symplectic.point y 0).p u
  have hh (x : Phase l) (y : E) :
      op F (F.vec x) * op F y - op F y * op F (F.vec x) =
        (2*I*C.B (F.vec x) y) • (1 : Module.End ℂ (Model l)) := by
    obtain ⟨a,b,rfl⟩ := split_vec F y
    rw [map_add,map_smul,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,add_sub_add_comm,
      ← smul_sub,ht,ht,map_add,map_smul,smul_eq_mul,mul_add,mul_left_comm _ I,add_smul,smul_smul]
  intro x y
  obtain ⟨a,b,rfl⟩ := split_vec F x
  rw [map_add,map_smul,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,add_sub_add_comm,
    ← smul_sub,hh,hh,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    mul_add,mul_left_comm _ I,add_smul,smul_smul]

end BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
