import CombUnipotent.Cartans.RealParameterDConjugacy
import CombUnipotent.Cartans.RealParameterSpSubcoset

/-! # Restriction of the marked parameters and conjugacy relation in type D -/

noncomputable section

namespace BMSZ.Counting.CartanD.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open RealTorus
open CartanB.Langlands (Axis N onTorus real_lines lattice_product)
variable {t s r n : ℕ} {A B G M : Type} [Fintype A] [AddCommGroup M]
  {e : B ⊕ G ≃ Merged t s r A} {o : Axis t s r A ≃ Fin n}
  (a : B ⊕ G → ℤ) (j : M →+ (B ⊕ G → ℤ))

structure Subcoset (e : B ⊕ G ≃ Merged t s r A) (o : Axis t s r A ≃ Fin n) where
  chart : SignedPerm (Merged t s r A)
  family : Gamma ((ξ e chart).comp j) (base e o chart + twice (ξ e chart a))

def restriction (e : B ⊕ G ≃ Merged t s r A) (o : Axis t s r A ≃ Fin n) :
    Parameter e o ≃ Subcoset a j e o where
  toFun x := ⟨x.chart, x.family.restrict a j⟩
  invFun x := ⟨x.chart, (Gamma.restriction a j _ _).symm x.family⟩
  left_inv x := congrArg (Parameter.mk x.chart) ((Gamma.restriction a j _ _).symm_apply_apply _)
  right_inv x := congrArg (Subcoset.mk x.chart) ((Gamma.restriction a j _ _).apply_symm_apply _)

variable {a j}

def Subcoset.conjugate (g : N t s r A) (x y : Subcoset a j e o) :=
  y.chart = incl g * x.chart ∧
    ∀ μ, y.family.atWeight μ = (x.family.atWeight μ).comp (onTorus g)

def Subcoset.cross (u : CartanSp.Cross B G) (x y : Subcoset a j e o) :=
  y.chart = x.chart * (block e u)⁻¹ ∧ x.family.TensorStep y.family

variable (a j) (x y : Parameter e o)

theorem restriction_conjugate (g : N t s r A) :
    Conjugate g x y ↔
      Subcoset.conjugate g (restriction a j e o x) (restriction a j e o y) := by
  refine and_congr_right fun he ↦ Gamma.transport_restrict a j y.family x.family (onTorus g) ?_
  intro ν
  rw [ξ, ξ, he, map_mul, merge_incl, lattice_product]
  exact pull_algebraic (real_lines g) _

theorem restriction_cross (u : CartanSp.Cross B G) :
    Cross u x y ↔ Subcoset.cross u (restriction a j e o x) (restriction a j e o y) :=
  and_congr_right fun _ ↦ Gamma.tensor_restrict a j x.family y.family

def allowedClasses (P : SignedPerm (Merged t s r A) → Prop) (J : N t s r A → Prop) :
    Quot (fun x y : {x : Parameter e o // P x.chart} ↦
      ∃ g, J g ∧ Conjugate g y.val x.val) ≃
    Quot (fun x y : {x : Subcoset a j e o // P x.chart} ↦
      ∃ g, J g ∧ Subcoset.conjugate g y.val x.val) :=
  Quot.congr ((restriction a j e o).subtypeEquiv (fun _ ↦ Iff.rfl)) fun u v ↦
    exists_congr fun g ↦ and_congr_right fun _ ↦ restriction_conjugate a j v.val u.val g

def restriction_classes :
    Classes e o ≃
      Quot (fun x y : Subcoset a j e o ↦ ∃ g, Subcoset.conjugate g y x) :=
  Quot.congr (restriction a j e o) fun u v ↦
    exists_congr fun g ↦ eq_comm.trans
      ((conjugate_iff g v u).symm.trans (restriction_conjugate a j v u g))

end BMSZ.Counting.CartanD.Langlands
