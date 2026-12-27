import CombUnipotent.Cartans.RealParameterSpConjugacy
import CombUnipotent.Cartans.RealParameterSpSubcoset

/-! # Restriction of the marked parameters and conjugacy relation in types C and M -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open RealTorus CartanB
open CartanB.Langlands (real_lines lattice_product)
variable {t k : ℕ} {A B G M : Type} [Fintype A] [AddCommGroup M]
  {m : Bool} {e : B ⊕ G ≃ Axis t k A} {d : Roots t k A}
  (a : B ⊕ G → ℤ) (j : M →+ (B ⊕ G → ℤ))

structure Subcoset (m : Bool) (e : B ⊕ G ≃ Axis t k A) (d : Roots t k A) where
  chart : SignedPerm (Axis t k A)
  family : Meta.Family m ((lattice e chart).comp j)
    (baseWeight m e d chart + twice (lattice e chart a))

def restriction (m : Bool) (e : B ⊕ G ≃ Axis t k A) (d : Roots t k A) :
    Param m e d ≃ Subcoset a j m e d where
  toFun x := ⟨x.chart, x.family.restrict a j⟩
  invFun x := ⟨x.chart, (Meta.Family.restriction a j _ _ _).symm x.family⟩
  left_inv x := congrArg (Param.mk x.chart)
    ((Meta.Family.restriction a j _ _ _).symm_apply_apply _)
  right_inv x := congrArg (Subcoset.mk x.chart)
    ((Meta.Family.restriction a j _ _ _).apply_symm_apply _)

variable {a j}

def Subcoset.conjugate (g : N t k A) (x y : Subcoset a j m e d) :=
  y.chart = includeNormal g * x.chart ∧
    ∀ μ, y.family.atWeight μ = (x.family.atWeight μ).comp (Meta.pullUp g)

def Subcoset.cross (u : CartanSp.Cross B G) (x y : Subcoset a j m e d) :=
  y.chart = x.chart * (block e u)⁻¹ ∧ x.family.TensorStep y.family

variable (a j) (x y : Param m e d)

theorem restriction_conjugate (g : N t k A) :
    Conjugate g x y ↔
      Subcoset.conjugate g (restriction a j m e d x) (restriction a j m e d y) := by
  refine and_congr_right fun he ↦
    Meta.Family.transport_restrict a j y.family x.family (Meta.pullUp g) ?_
  intro ν
  rw [he, lattice_product]
  exact congrArg (fun χ ↦ χ.comp (Meta.project t k A))
    (pull_algebraic (real_lines (expand g)) (lattice e x.chart ν))

theorem restriction_cross (u : CartanSp.Cross B G) :
    Cross u x y ↔ Subcoset.cross u (restriction a j m e d x) (restriction a j m e d y) :=
  and_congr_right fun _ ↦ Meta.Family.tensor_restrict a j x.family y.family

def allowedClasses (P : SignedPerm (Axis t k A) → Prop) (J : N t k A → Prop) :
    Quot (fun x y : {x : Param m e d // P x.chart} ↦
      ∃ g, J g ∧ Conjugate g y.val x.val) ≃
    Quot (fun x y : {x : Subcoset a j m e d // P x.chart} ↦
      ∃ g, J g ∧ Subcoset.conjugate g y.val x.val) :=
  Quot.congr ((restriction a j m e d).subtypeEquiv (fun _ ↦ Iff.rfl)) fun u v ↦
    exists_congr fun g ↦ and_congr_right fun _ ↦ restriction_conjugate a j v.val u.val g

def restriction_classes (h : Covariant d) :
    Classes m e d ≃
      Quot (fun x y : Subcoset a j m e d ↦ ∃ g, Subcoset.conjugate g y x) :=
  Quot.congr (restriction a j m e d) fun u v ↦
    exists_congr fun g ↦ eq_comm.trans
      ((conjugate_iff h g v u).symm.trans (restriction_conjugate a j v u g))

end BMSZ.Counting.CartanSp.Langlands
