import CombUnipotent.Cartans.RealMatrixSpKernel

/-! # The real normalizer quotients with their actual actions on the Cartan tori -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData
variable {I : Type}

open Lines Sum
variable {t s r : ℕ} {A : Type}

open Module.End Regular Change
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {E : ClassicalSpace W}
  {H : Subgroup (V ≃ₗ[ℂ] V)} {N : Subgroup (W ≃ₗ[ℂ] W)}

open Roots

structure FiniteWeyl (B : Chart t s r A) (G : Type) [Group G] where
  incl : G →* SignedPerm (Axes t s r A)
  injective : Function.Injective incl
  image : ∀ e, Allowed B.data e ↔ ∃! g, onLines (incl g) = e

namespace FiniteWeyl
variable {k : ℕ}

def sp (t k : ℕ) (A : Type) :
    FiniteWeyl (Chart.realSympl t k A) (CartanSp.Normal (Fin t) A k) where
  incl := CartanSp.includeNormal
  injective := CartanSp.includeNormal_injective
  image := Chart.symplectic_image _ rfl

def qsp (t s r : ℕ) :
    FiniteWeyl (Chart.quatSympl t s r) (Q.QC t s r) where
  incl := (Q.embed _ (Equiv.refl _)).toMonoidHom.comp (CartanQ.realMap _ blocks)
  injective := Q.c_injective
  image := Q.c_image

def qso (t k : ℕ) :
    FiniteWeyl (Chart.quatOrth t k) (Q.QD t k) where
  incl := (Q.embed _ (Q.only _)).toMonoidHom.comp (CartanQ.realMap _ permute)
  injective := Q.d_injective
  image := Q.d_image

variable {B : Chart t s r A} {G : Type} [Group G] (F : FiniteWeyl B G)

def lines := onLines.comp F.incl

theorem faithful : Function.Injective F.lines := onLines_injective.comp F.injective

theorem allowed (g : G) : Allowed B.data (F.lines g) :=
  (F.image _).mpr ⟨g,rfl,fun _ h ↦ F.faithful h⟩

variable [Fintype A] (p : Position C H B)

def quotient : p.Weyl ≃* G := p.quotient F.lines F.faithful F.image

def project : Position.RealNormalizer C H →* G :=
  (F.quotient p).toMonoidHom.comp (QuotientGroup.mk' p.action.ker)

theorem project_eq (g : Position.RealNormalizer C H) :
    F.lines (F.project p g) = p.action g := by
  let j := p.onto F.lines F.faithful F.image
  let y : p.action.range := ⟨p.action g,⟨g,rfl⟩⟩
  exact congrArg Subtype.val (j.apply_symm_apply y)

theorem transport (g : Position.RealNormalizer C H) (a b : H) :
    (∀ x, g.val (a.val x) = b.val (g.val x)) ↔
    (p.torus a).val = (p.torus b).val ∘ F.lines (F.project p g) := by
  rw [F.project_eq]
  exact p.transport_iff p (p.carries g) _ _
end FiniteWeyl

end BMSZ.Counting.RealMatrix.Standard
