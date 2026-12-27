import CombUnipotent.Cartans.RealMatrixSpReading

/-! # Marked families on a symplectic Cartan and its twofold cover -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeSpModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Change Regular Lines Sum Standard CartanSp CartanSp.Langlands
variable {t k n : ℕ} {A B G : Type} [Fintype A]
  {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H : Subgroup (V ≃ₗ[ℂ] V)} {m : Bool}

variable {e : B ⊕ G ≃ Axis t k A} {o : Axis t k A ≃ Fin n}

/-- Retain the Cartan subgroup, its actual eigenlines and the whole family on the cover. -/
structure Marked (C : ClassicalSpace V) (m : Bool) (e : B ⊕ G ≃ Axis t k A)
    (o : Axis t k A ≃ Fin n) where
  group : Subgroup (V ≃ₗ[ℂ] V)
  place : Standard.Position C group (Chart.realSympl t k A)
  param : Param m e (fromSpace o)

namespace Marked
variable (x y : Marked C m e o)

theorem isCartan [FiniteDimensional ℂ V] : IsCartan C x.group :=
  x.place.isCartan

abbrev cover := Meta.above x.place

def character (ν : B ⊕ G → ℤ) : x.cover →* ℂ :=
  (x.param.family.atWeight ν).comp (Meta.aboveEquiv x.place).toMonoidHom

def sameCharacter (f : V ≃ₗ[ℂ] V) :=
  ∀ ν (h : x.cover) (k : y.cover), (∀ v, f (h.val.1.val v) = k.val.1.val (f v)) →
    h.val.2 = k.val.2 → y.character ν k = x.character ν h

def relatedBy (f : V ≃ₗ[ℂ] V) :=
  Sends C f x.group y.group ∧ sameLines x.place y.place x.param.chart y.param.chart f ∧
    x.sameCharacter y f

def Related := ∃ f, x.relatedBy y f
end Marked

end BMSZ.Counting.RealMatrix.TypeSpModel
