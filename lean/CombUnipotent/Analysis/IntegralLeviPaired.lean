import CombUnipotent.Analysis.IntegralLeviAlternating

/-! # Rank-one changes of paired grades -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


open SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

open StringSpace OrthogonalFamily

open scoped Classical
variable {l : ℕ} {A : StringFamily C l} {k : Kind}

namespace Levi
open BMSZ.Analysis.SectionTen.Moment
variable {B : Subgroup (V ≃ₗ[ℂ] V)}
  {χ θ : C.complexK →* ℂ} {p q : C.complexK}
variable {v w z y : V} {a b c : ℂ} (hd : C.d = -1) (hv : C.S v = v) (hw : C.S w = -w)

section
omit [FiniteDimensional ℂ V]

include hd hv in
theorem plus_left (x : V) : C.B v (C.S x) = -(C.B v x) := by
  rw [form_grade (hv.trans (one_smul ℂ _).symm),hd,mul_one,neg_one_mul]

include hd hw in
theorem minus_left (x : V) : C.B w (C.S x) = C.B w x := by
  rw [form_grade (hw.trans (neg_one_smul ℂ _).symm),hd,neg_mul_neg,one_mul,one_mul]

include hd hv in
theorem plus_zero (hy : C.S y = y) : C.B v y = 0 := by
  have h := plus_left hd hv y
  rw [hy,eq_comm,neg_eq_self] at h
  exact h

include hd hw in
theorem minus_zero (hy : C.S y = -y) : C.B w y = 0 := by
  have h := minus_left hd hw y
  rw [hy,map_neg,neg_eq_self] at h
  exact h

def plusMap (C : ClassicalSpace V) (v w : V) : Module.End ℂ V := (C.B w).smulRight v

def minusMap (C : ClassicalSpace V) (v w : V) : Module.End ℂ V :=
  (LinearMap.flip C.B v).smulRight w

def changeMap (C : ClassicalSpace V) (v w : V) (a b : ℂ) : Module.End ℂ V :=
  1 + a • plusMap C v w + b • minusMap C v w

theorem change_apply (v w x : V) (a b : ℂ) :
    changeMap C v w a b x = x + (a*C.B w x) • v + (b*C.B x v) • w := by
  change x + a • (C.B w x • v) + b • (C.B x v • w) = _
  rw [smul_smul,smul_smul]

include hd hv hw in
theorem change_grade (x : V) (a b : ℂ) :
    C.S (changeMap C v w a b x) = changeMap C v w a b (C.S x) := by
  have h : C.B (C.S x) v = -(C.B x v) := by
    rw [C.S_move,hv,hd,neg_one_mul]
  rw [change_apply,change_apply,map_add,map_add,map_smul,map_smul,hv,hw,h,
    minus_left hd hw,mul_neg,neg_smul,smul_neg]

include hd hv hw in
theorem change_form (h : a+b+a*b*C.B w v=0) (x y : V) :
    C.B (changeMap C v w a b x) (changeMap C v w a b y) = C.B x y := by
  simp only [change_apply,BilinForm.add_left,BilinForm.add_right,
    BilinForm.smul_left,BilinForm.smul_right,plus_zero hd hv hv,minus_zero hd hw hw]
  rw [C.B_swap y v,C.B_swap w v,C.B_swap w x]
  linear_combination (C.ε * C.B w x * C.B y v + C.B x v * C.B w y) * h
end

def changePair (hd : C.d = -1) (hv : C.S v = v) (hw : C.S w = -w)
    (h : a+b+a*b*C.B w v=0) : C.complexK :=
  make C (changeMap C v w a b) (change_form hd hv hw h) (fun x ↦ change_grade hd hv hw x a b)

variable (h : a+b+a*b*C.B w v=0)

theorem pair_apply (x : V) :
    (changePair hd hv hw h).val x = x + (a*C.B w x) • v + (b*C.B x v) • w :=
  change_apply _ _ _ _ _

theorem pair_plus (hy : C.S y = y) :
    (changePair hd hv hw h).val y = y + (a*C.B w y) • v := by
  rw [pair_apply,plus_zero hd hy hv,mul_zero,zero_smul,add_zero]

theorem pair_minus (hy : C.S y = -y) :
    (changePair hd hv hw h).val y = y + (b*C.B y v) • w := by
  rw [pair_apply,minus_zero hd hw hy,mul_zero,zero_smul,add_zero]

theorem pair_det :
    gradeDet C (changePair hd hv hw h).val 1 = 1 + a*C.B w v := by
  exact det_rank_one (grade_stable _ _) (Module.End.mem_eigenspace_iff.mpr
    (hv.trans (one_smul ℂ _).symm)) (a • C.B w)
    (fun _ hy ↦ pair_plus hd hv hw h ((Module.End.mem_eigenspace_iff.mp hy).trans
      (one_smul _ _)))

end Levi

end BMSZ.ClassicalSpace.PolarOrbit.Graded
