import CombUnipotent.Cartans.RealParameterBConjugacy
import CombUnipotent.Cartans.RealParameterSpSubcoset

/-! # Restriction of the marked parameters and conjugacy relation in type B -/

noncomputable section

namespace BMSZ.Counting.CartanB.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open RealTorus
variable {t s r : ℕ} {A B G M : Type} [Fintype A] [AddCommGroup M]
  {e : B ⊕ G ≃ Axis t s r A} {d : ChoiceOfRoots t s r A}
  (a : B ⊕ G → ℤ) (j : M →+ (B ⊕ G → ℤ))

structure Subcoset (e : B ⊕ G ≃ Axis t s r A) (d : ChoiceOfRoots t s r A) where
  chart : SignedPerm (Axis t s r A)
  family : Gamma ((lattice e chart).comp j) (baseWeight e d chart + twice (lattice e chart a))

def restriction (e : B ⊕ G ≃ Axis t s r A) (d : ChoiceOfRoots t s r A) :
    Parameter e d ≃ Subcoset a j e d where
  toFun x := ⟨x.chart, x.family.restrict a j⟩
  invFun x := ⟨x.chart, (Gamma.restriction a j _ _).symm x.family⟩
  left_inv x := congrArg (Parameter.mk x.chart) ((Gamma.restriction a j _ _).symm_apply_apply _)
  right_inv x := congrArg (Subcoset.mk x.chart) ((Gamma.restriction a j _ _).apply_symm_apply _)

variable {a j}

def Subcoset.conjugate (g : N t s r A) (x y : Subcoset a j e d) :=
  y.chart = realIncl g * x.chart ∧
    ∀ μ, y.family.atWeight μ = (x.family.atWeight μ).comp (onTorus g)

def Subcoset.cross (u : IntegralWeyl B G) (x y : Subcoset a j e d) :=
  y.chart = x.chart * (block e u)⁻¹ ∧ x.family.TensorStep y.family

variable (a j) (x y : Parameter e d)

theorem restriction_conjugate (g : N t s r A) :
    Conjugate g x y ↔
      Subcoset.conjugate g (restriction a j e d x) (restriction a j e d y) := by
  refine and_congr_right fun he ↦ Gamma.transport_restrict a j y.family x.family (onTorus g) ?_
  intro ν
  rw [he, lattice_product]
  exact pull_algebraic (real_lines g) _

theorem restriction_cross (u : IntegralWeyl B G) :
    Cross u x y ↔ Subcoset.cross u (restriction a j e d x) (restriction a j e d y) :=
  and_congr_right fun _ ↦ Gamma.tensor_restrict a j x.family y.family

def allowedClasses (P : SignedPerm (Axis t s r A) → Prop) (J : N t s r A → Prop) :
    Quot (fun x y : {x : Parameter e d // P x.chart} ↦
      ∃ g, J g ∧ Conjugate g y.val x.val) ≃
    Quot (fun x y : {x : Subcoset a j e d // P x.chart} ↦
      ∃ g, J g ∧ Subcoset.conjugate g y.val x.val) :=
  Quot.congr ((restriction a j e d).subtypeEquiv (fun _ ↦ Iff.rfl)) fun u v ↦
    exists_congr fun g ↦ and_congr_right fun _ ↦ restriction_conjugate a j v.val u.val g

def restriction_classes (h : Covariant d) :
    Classes e d ≃
      Quot (fun x y : Subcoset a j e d ↦ ∃ g, Subcoset.conjugate g y x) :=
  Quot.congr (restriction a j e d) fun u v ↦
    exists_congr fun g ↦ eq_comm.trans
      ((conjugate_iff h g v u).symm.trans (restriction_conjugate a j v u g))

end BMSZ.Counting.CartanB.Langlands
