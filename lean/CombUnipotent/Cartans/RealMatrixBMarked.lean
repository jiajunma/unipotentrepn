import CombUnipotent.Cartans.RealMatrixBTransport

/-! # The real type B parameter, its labelled lines and its characters on the original Cartan -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeBModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Change Regular Lines Sum
open CartanB.Langlands
open CartanB (realIncl IntegralWeyl)
attribute [local instance] oddDecidable
variable {t s r n : ℕ} {A B G : Type} [DecidableEq A] [Fintype A]
  {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H K : Subgroup (V ≃ₗ[ℂ] V)} {pos : Bool}

variable {e : B ⊕ G ≃ Axis t s r A} {o : Axis t s r A ≃ Fin n}

open RealTorus (Diagonal)

/-- Keep a real subgroup and the original character family on it. -/
structure Marked (C : ClassicalSpace V) (pos : Bool) (e : B ⊕ G ≃ Axis t s r A)
    (o : Axis t s r A ≃ Fin n) where
  group : Subgroup (V ≃ₗ[ℂ] V)
  place : Place C group t s r A pos
  param : Parameter e (Chamber.roots o pos)

namespace Marked
variable (x y : Marked C pos e o)

omit [DecidableEq A] in
theorem isCartan [FiniteDimensional ℂ V] : IsCartan C x.group :=
  (oddData t s r A pos).of_realization (odd_rank _ _ _ _).le
    (maximal_odd _ _ _ _ _) (position_iff.mpr ⟨x.place⟩)

def vector (i : LinesOf t s r A) : V :=
  x.place.P.map.symm (letter (inl (onLines x.param.chart i)))

theorem vector_eq (i : LinesOf t s r A) :
    x.place.P.map (x.vector i) = letter (inl (onLines x.param.chart i)) :=
  x.place.P.map.apply_symm_apply _

def character (ν : B ⊕ G → ℤ) : x.group →* ℂ :=
  (x.param.family.atWeight ν).comp (coordinate x.place).torus.toMonoidHom

def sameLines (f : V ≃ₗ[ℂ] V) :=
  ∀ i, ∃ c : ℂ, c ≠ 0 ∧ f (x.vector i) = c • y.vector i

def sameCharacter (f : V ≃ₗ[ℂ] V) :=
  ∀ ν (h : x.group) (k : y.group), (∀ v, f (h.val v) = k.val (f v)) →
    y.character ν k = x.character ν h

def relatedBy (f : V ≃ₗ[ℂ] V) :=
  Sends C f x.group y.group ∧ x.sameLines y f ∧ x.sameCharacter y f

def Related := ∃ f, x.relatedBy y f ∧ LinearMap.det f.toLinearMap = 1

theorem character_test (f : V ≃ₗ[ℂ] V) :
    x.sameCharacter y f ↔ ∀ ν (u v : Diagonal t s r A),
      intertwines (matrixOf (x.place.through y.place f)) u v →
      y.param.family.atWeight ν u = x.param.family.atWeight ν v := by
  constructor
  · intro hc ν u v
    obtain ⟨k,rfl⟩ := (coordinate y.place).torus.surjective u
    obtain ⟨h,rfl⟩ := (coordinate x.place).torus.surjective v
    intro hm
    exact hc ν h k (((coordinate x.place).transport (coordinate y.place) f h k).mpr
      ((FormData.intertwines_iff _ _ _).mp hm))
  · intro hc ν h k hm
    exact hc ν _ _ ((FormData.intertwines_iff _ _ _).mpr
      (((coordinate x.place).transport (coordinate y.place) f h k).mp hm))
end Marked

end BMSZ.Counting.RealMatrix.TypeBModel
