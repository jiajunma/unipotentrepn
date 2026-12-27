import CombUnipotent.Cartans.RealParameterQConjugacy
import CombUnipotent.Cartans.RealParameterQCross
import CombUnipotent.Cartans.RealParameterSpSubcoset

/-! # Restriction of the marked parameters and conjugacy relation in the quaternionic series -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open RealTorus CartanB
open CartanB.Langlands (lattice_product)
variable {t s r : ℕ} {B G M : Type} [AddCommGroup M]
  {axial : Bool} {e : B ⊕ G ≃ I t s r} {d : Roots t s r}
  (a : B ⊕ G → ℤ) (j : M →+ (B ⊕ G → ℤ))

structure Subcoset (axial : Bool) (e : B ⊕ G ≃ I t s r) (d : Roots t s r) where
  chart : SignedPerm (I t s r)
  family : Gamma ((lattice e chart).comp j)
    (baseWeight axial e d chart + twice (lattice e chart a))

def restriction (axial : Bool) (e : B ⊕ G ≃ I t s r) (d : Roots t s r) :
    Param axial e d ≃ Subcoset a j axial e d where
  toFun x := ⟨x.chart, x.family.restrict a j⟩
  invFun x := ⟨x.chart, (Gamma.restriction a j _ _).symm x.family⟩
  left_inv x := congrArg (Param.mk x.chart) ((Gamma.restriction a j _ _).symm_apply_apply _)
  right_inv x := congrArg (Subcoset.mk x.chart) ((Gamma.restriction a j _ _).apply_symm_apply _)

variable {a j}

def Subcoset.conjugate (g : SignedPerm (I t s r))
    (hg : Lines.RealLines (Lines.onLines g))
    (x y : Subcoset a j axial e d) :=
  y.chart = g * x.chart ∧
    ∀ μ, y.family.atWeight μ = (x.family.atWeight μ).comp (pull g hg)

def Subcoset.cross (u : CartanSp.Cross B G) (x y : Subcoset a j axial e d) :=
  y.chart = x.chart * (block e u)⁻¹ ∧ x.family.TensorStep y.family

variable (a j) (x y : Param axial e d)

theorem restriction_conjugate (g : SignedPerm (I t s r))
    (hg : Lines.RealLines (Lines.onLines g)) :
    (y.chart = g * x.chart ∧
      ∀ ν, y.family.atWeight ν = (x.family.atWeight ν).comp (pull g hg)) ↔
      Subcoset.conjugate g hg (restriction a j axial e d x)
      (restriction a j axial e d y) := by
  refine and_congr_right fun he ↦ Gamma.transport_restrict a j y.family x.family (pull g hg) ?_
  intro ν
  rw [he, lattice_product]
  exact pull_algebraic hg _

theorem restriction_cross (u : CartanSp.Cross B G) :
    Cross u x y ↔ Subcoset.cross u (restriction a j axial e d x)
      (restriction a j axial e d y) :=
  and_congr_right fun _ ↦ Gamma.tensor_restrict a j x.family y.family

def allowedClasses (P : SignedPerm (I t s r) → Prop) (J : SignedPerm (I t s r) → Prop) :
    Quot (fun x y : {x : Param axial e d // P x.chart} ↦
      ∃ g, J g ∧ ∃ hg : Lines.RealLines (Lines.onLines g),
        x.val.chart = g * y.val.chart ∧ ∀ ν, x.val.family.atWeight ν =
          (y.val.family.atWeight ν).comp (pull g hg)) ≃
    Quot (fun x y : {x : Subcoset a j axial e d // P x.chart} ↦
      ∃ g, J g ∧ ∃ hg, Subcoset.conjugate g hg y.val x.val) :=
  Quot.congr ((restriction a j axial e d).subtypeEquiv (fun _ ↦ Iff.rfl)) fun u v ↦
    exists_congr fun g ↦ and_congr_right fun _ ↦
      exists_congr fun hg ↦ restriction_conjugate a j v.val u.val g hg

end BMSZ.Counting.CartanQ.Langlands
