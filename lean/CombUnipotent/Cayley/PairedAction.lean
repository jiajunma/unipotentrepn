import CombUnipotent.Cayley.DualGrades

/-! # The full group on the positive grade is the linear complexified compact group for paired grades -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace Levi
open St

open Moment.Mode
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {t : Normal C}
variable [FiniteDimensional ℂ V]
variable {s : Analysis.Kind}
open BMSZ.ClassicalSpace.PolarOrbit BMSZ.Analysis.SectionTen.Moment.Cycle BMSZ.Orbit.MYD
variable {G : Type*} [Group G] {p : PolarOrbit.Cover G C}
  {E : ILS} {η : G →* ℂ} {χ : G → ℂ}
namespace Lift
variable {a b : V ≃ₗ[ℂ] V} {i j : G}

open PolarOrbit.Graded.Levi
variable (hd : C.d = -1)
abbrev AutPlus (C : ClassicalSpace V) := Plus C ≃ₗ[ℂ] Plus C

def positive (C : ClassicalSpace V) : C.complexK →* AutPlus C where
  toFun g := (grade_stable g 1).auto
  map_one' := LinearEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := LinearEquiv.ext fun _ ↦ rfl

theorem positive_apply (g : C.complexK) (x : Plus C) :
    (positive C g x).val = g.val x.val := rfl

theorem positive_det (g : C.complexK) :
    LinearMap.det (positive C g).toLinearMap = gradeDet C g.val 1 :=
  (grade_stable g 1).det.symm

def negative (hd : C.d = -1) (g : AutPlus C) : Minus C ≃ₗ[ℂ] Minus C :=
  ((duality hd).trans g.symm.dualMap).trans (duality hd).symm

def extend (hd : C.d = -1) (g : AutPlus C) : V ≃ₗ[ℂ] V :=
  ((sumEquiv C).symm.trans (g.prodCongr (negative hd g))).trans (sumEquiv C)

include hd

theorem preserve_pair (g : AutPlus C) (y : Minus C) (x : Plus C) :
    C.B (negative hd g y).val (g x).val = C.B y.val x.val := by
  change duality hd (negative hd g y) (g x) = duality hd y x
  rw [negative,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,LinearEquiv.trans_apply,
    LinearEquiv.dualMap_apply,g.symm_apply_apply]

theorem extend_apply (g : AutPlus C) (x : Plus C) (y : Minus C) :
    extend hd g (x.val + y.val) = (g x).val + (negative hd g y).val := by
  change extend hd g (sumEquiv C (x,y)) = _
  rw [extend,LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem extend_compact (g : AutPlus C) : extend hd g ∈ C.complexK := by
  apply C.mem_complexK.mpr
  constructor
  · intro v w
    obtain ⟨x,y,rfl⟩ := decompose C v
    obtain ⟨u,z,rfl⟩ := decompose C w
    rw [extend_apply,extend_apply]
    simp only [BilinForm.add_left,BilinForm.add_right,plus_zero hd (plus _) (plus _),
      minus_zero hd (minus _) (minus _),preserve_pair]
    rw [C.B_swap (negative hd g z).val (g x).val,C.B_swap z.val x.val,preserve_pair]
  intro v
  obtain ⟨x,y,rfl⟩ := decompose C v
  rw [extend_apply,map_add,map_add C.S,plus,minus,plus,minus]
  have h := extend_apply hd g x (-y)
  rw [map_neg,Submodule.coe_neg,Submodule.coe_neg] at h
  exact h.symm

theorem positive_bijective : Function.Bijective (positive C) := by
  constructor
  · intro g h he
    apply inv_mul_eq_one.mp
    apply fixed_plus hd
    intro v hv
    let x : Plus C := ⟨v,mem_eigenspace_iff.mpr (by rw [hv,one_smul])⟩
    have hh : positive C (g⁻¹*h) = 1 := by rw [map_mul,map_inv,he,inv_mul_cancel]
    exact congrArg (fun f : AutPlus C ↦ (f x).val) hh
  · intro g
    refine ⟨⟨_,extend_compact hd g⟩,LinearEquiv.ext fun x ↦ Subtype.ext ?_⟩
    have h := extend_apply hd g x 0
    rw [map_zero,Submodule.coe_zero,add_zero,add_zero] at h
    exact h

def generalLinear (hd : C.d = -1) : C.complexK ≃* AutPlus C :=
  MulEquiv.ofBijective _ (positive_bijective hd)

end Lift

end Levi

end BMSZ.Cayley
