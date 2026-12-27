import CombUnipotent.Cartans.RealMatrixToral

/-! # Common weights separate the complexified real Lie algebra -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable {U : Type} [AddCommGroup U] [Module ℝ U] {C : ClassicalSpace V}

namespace Toral
variable (F : Toral C U)

abbrev Dual := Module.Dual ℂ F.complexification

def weights : Set F.Dual := {f | ∃ x : V, x ≠ 0 ∧
  ∀ A : F.complexification, A.val x = f A • x}

def evalAt (x y : V) : F.Dual where
  toFun A := C.B (A.val x) y / C.B x y
  map_add' A B := by simp [add_div]
  map_smul' c A := by simp [mul_div_assoc]

theorem common_weight (μ : U → ℂ) {x : V} (hx : x ∈ F.joint μ) (hn : x ≠ 0) :
    ∃ f : F.Dual, ∀ A : F.complexification, A.val x = f A • x := by
  obtain ⟨y,hy⟩ : ∃ y, C.B x y ≠ 0 := by
    by_contra! h
    exact hn (C.nondegenerate.1 x h)
  refine ⟨F.evalAt x y,fun A ↦ ?_⟩
  change A.val x = (C.B (A.val x) y / C.B x y) • x
  obtain ⟨A,hA⟩ := A
  induction hA using Submodule.span_induction with
  | mem A h =>
    obtain ⟨u,rfl⟩ := h
    rw [(F.joint_iff μ x).mp hx,LinearMap.BilinForm.smul_left,mul_div_cancel_right₀ _ hy]
  | zero => simp
  | add A B _ _ ha hb =>
    rw [LinearMap.add_apply,map_add,LinearMap.add_apply,add_div,add_smul,← ha,← hb]
  | smul c A _ ha =>
    rw [LinearMap.smul_apply,LinearMap.BilinForm.smul_left,mul_div_assoc,← smul_smul,← ha]

theorem separates [FiniteDimensional ℂ V] (A : F.complexification) (h : ∀ f ∈ F.weights, f A = 0) : A = 0 := by
  suffices hs : ⊤ ≤ LinearMap.ker A.val by
    exact Subtype.ext (LinearMap.ker_eq_top.mp (top_unique hs))
  rw [← F.common]
  refine iSup_le fun μ x hx ↦ ?_
  rw [LinearMap.mem_ker]
  by_cases hn : x = 0
  · rw [hn,map_zero]
  obtain ⟨f,hf⟩ := F.common_weight μ hx hn
  rw [hf,h f ⟨x,hn,hf⟩,zero_smul]

def restrict (f : F.Dual) : U →ₗ[ℝ] ℂ where
  toFun u := f (F.lift u)
  map_add' u v := by rw [show F.lift (u+v) = F.lift u + F.lift v from Subtype.ext (F.add u v),
    map_add]
  map_smul' c u := by rw [show F.lift (c • u) = (c:ℂ) • F.lift u from Subtype.ext (F.smul c u),
    map_smul,Complex.real_smul,smul_eq_mul]; rfl

theorem restrict_injective : Function.Injective F.restrict := by
  intro f g h
  apply LinearMap.ext
  rintro ⟨A,hA⟩
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨u,rfl⟩ := hA
    exact DFunLike.congr_fun h u
  | zero => exact (map_zero f).trans (map_zero g).symm
  | add A B ha hb hf hg =>
    change f (⟨A,ha⟩ + ⟨B,hb⟩) = g (⟨A,ha⟩ + ⟨B,hb⟩)
    rw [map_add,map_add,hf,hg]
  | smul c A ha hf =>
    change f (c • ⟨A,ha⟩) = g (c • ⟨A,ha⟩)
    rw [map_smul,map_smul,hf]

end Toral

end BMSZ.Counting.RealMatrix.Regular
