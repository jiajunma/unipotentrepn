import CombUnipotent.Analysis.IntegralGoodFibre
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-! # The commutative theta lift with both moment actions -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module TensorProduct
open scoped Classical TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S] {G H : Type*}
  {A M N : Type*} [AddCommGroup A] [Module R A] [Module S A] [SMulCommClass R S A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

/-- The source compact action on the joint algebra can already include
the vacuum character. Relations on pure tensors generate the relations
on all tensors by additivity. -/
def diagonal (R S : Type*) [CommRing R] [CommRing S]
    {A M : Type*} [AddCommGroup A] [Module R A] [Module S A] [SMulCommClass R S A]
    [AddCommGroup M] [Module R M] (a : G → A → A) (u : G → M →+ M) :
    Submodule S (A ⊗[R] M) :=
  Submodule.span S {z | ∃ g x y, (a g x ⊗ₜ[R] u g y) - (x ⊗ₜ[R] y) = z}

abbrev Theta (R S : Type*) [CommRing R] [CommRing S]
    {A M : Type*} [AddCommGroup A] [Module R A] [Module S A] [SMulCommClass R S A]
    [AddCommGroup M] [Module R M] (a : G → A → A) (u : G → M →+ M) :=
  (A ⊗[R] M) ⧸ diagonal R S a u

variable {a : G → A → A} {u : G → M →+ M}

theorem diagonal_eq (R S : Type*) [CommRing R] [CommRing S]
    {A M : Type*} [AddCommGroup A] [Module R A] [Module S A] [SMulCommClass R S A]
    [AddCommGroup M] [Module R M] (a : G → A → A) (u : G → M →+ M) (g : G) (x : A) (y : M) :
    (diagonal R S a u).mkQ (a g x ⊗ₜ[R] u g y) = (diagonal R S a u).mkQ (x ⊗ₜ[R] y) := by
  rw [← sub_eq_zero,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨g,x,y,rfl⟩)

theorem diagonal_le {p : (A ⊗[R] M) →ₗ[S] N}
    (h : ∀ g x y, p (a g x ⊗ₜ[R] u g y) = p (x ⊗ₜ[R] y)) :
    diagonal R S a u ≤ p.ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,x,y,rfl⟩
  exact LinearMap.mem_ker.mpr (by rw [map_sub,h,sub_self])

/-- A quotient of the commutative lift. With $p$ the quotient map this
also models the lift itself. -/
structure ThetaQuotient (a : G → A → A) (u : G → M →+ M)
    (p : (A ⊗[R] M) →ₗ[S] N) : Prop where
  onto : Function.Surjective p
  invariant : ∀ g x y, p (a g x ⊗ₜ[R] u g y) = p (x ⊗ₜ[R] y)

namespace ThetaQuotient

theorem of_map {f : Theta R S a u →ₗ[S] N} (hf : Function.Surjective f) :
    ThetaQuotient a u (f.comp (diagonal R S a u).mkQ) := by
  refine ⟨hf.comp (diagonal R S a u).mkQ_surjective,?_⟩
  intro g x y
  rw [LinearMap.comp_apply,diagonal_eq,LinearMap.comp_apply]

theorem identity : ThetaQuotient a u (diagonal R S a u).mkQ :=
  ⟨(diagonal R S a u).mkQ_surjective,diagonal_eq R S a u⟩

end ThetaQuotient

/-- Stability under an additive action. The coordinate algebra may move
under the acting group, so linearity over the polynomial ring is not imposed. -/
def Stable (t : H → N →+ N) (T : Submodule S N) : Prop := ∀ h x, x ∈ T → t h x ∈ T

variable {t : H → N →+ N} {T : Submodule S N}

def Stable.restrict (ht : Stable t T) (h : H) : T →+ T where
  toFun x := ⟨t h x.val,ht h x.val x.prop⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

def Stable.modulo (ht : Stable t T) (h : H) : N ⧸ T →+ N ⧸ T :=
  QuotientAddGroup.lift T.toAddSubgroup (T.mkQ.toAddMonoidHom.comp (t h))
    (fun x hx ↦ (Submodule.Quotient.mk_eq_zero _).mpr (ht h x hx))

theorem Stable.modulo_mk (ht : Stable t T) (h : H) (x : N) :
    ht.modulo h (T.mkQ x) = T.mkQ (t h x) := rfl

theorem Stable.between {U : Submodule S N} (ht : Stable t T) (hu : Stable t U) :
    Stable ht.restrict (U.comap T.subtype) :=
  fun h x hx ↦ hu h x.val hx

end BMSZ.Analysis.SectionTen.Moment
