import CombUnipotent.Cartans.RealFrameQShapes

/-! # Classifying subgroups carrying the complete families in a prescribed coset -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module RealMatrix Regular Standard
open Cartans Diagonal
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {p q n t s r u : ℕ}
  {U U' : Subgroup (V ≃ₗ[ℂ] V)} {G : Type} [Fintype G]

abbrev AtC (C : ClassicalSpace V) (U : Subgroup (V ≃ₗ[ℂ] V)) (x : CShape u G p q) :=
  Standard.Position C U (Chart.quatSympl x.pairs x.s x.r)

abbrev AtD (C : ClassicalSpace V) (U : Subgroup (V ≃ₗ[ℂ] V)) (x : DShape u G) :=
  Standard.Position C U (Chart.quatOrth x.pairs x.k)

/-- The given subgroup itself supports a family with the prescribed numbers
of bad and good weights. No shape index has yet been imposed. -/
def SupportsC (C : ClassicalSpace V) (U : Subgroup (V ≃ₗ[ℂ] V)) (u : ℕ) (G : Type) : Prop :=
  ∃ (t s r : ℕ) (e : Letters u ⊕ G ≃ Axis (Fin t) (Planes s r))
    (x : Marked C (modelC (Equiv.refl _) s r) e (Fintype.equivFin _)), x.group = U

def SupportsD (C : ClassicalSpace V) (U : Subgroup (V ≃ₗ[ℂ] V)) (u : ℕ) (G : Type) : Prop :=
  ∃ (t k : ℕ) (e : Letters u ⊕ G ≃ Axis (Fin t) (Fin k))
    (x : Marked C (modelD (Equiv.refl _) k) e (Fintype.equivFin _)),
    x.group = U ∧ x.preferred

theorem InC.support (d : InC C p q) :
    SupportsC C U u G ↔ ∃ x : CShape u G p q, Nonempty (AtC C U x) := by
  constructor
  · rintro ⟨t,s,r,e,x,rfl⟩
    have hs := (x.place.compact_signature d.hd d.he).symm.trans d.hs
    rw [Prod.mk.injEq] at hs
    exact ⟨⟨t,s,r,by omega,by omega,⟨e,x.read,x.good,by simp⟩⟩,⟨x.place⟩⟩
  · rintro ⟨x,⟨a⟩⟩
    obtain ⟨e,v,hv,_⟩ := x.admissible
    exact ⟨_,_,_,e,Marked.make (M := modelC (Equiv.refl _) _ _) a _ v hv,rfl⟩

theorem support_D :
    SupportsD C U u G ↔ ∃ x : DShape u G, Nonempty (AtD C U x) := by
  constructor
  · rintro ⟨t,k,e,x,rfl,hp⟩
    exact ⟨⟨t,k,⟨e,x.read,x.good,fun _ ↦ x.preferred_iff.mp hp⟩⟩,⟨x.place⟩⟩
  · rintro ⟨x,⟨a⟩⟩
    obtain ⟨e,v,hv,hp⟩ := x.admissible
    refine ⟨_,_,e,Marked.make (M := modelD (Equiv.refl _) _) a _ v hv,rfl,?_⟩
    erw [Marked.preferred_iff,Marked.read_make]
    exact hp rfl

end BMSZ.Counting.CartanQ.Langlands
