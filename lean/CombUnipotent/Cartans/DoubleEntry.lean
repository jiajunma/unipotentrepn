import CombUnipotent.Cartans.Refinement

/-! # Signed Cartan orbits for a one or two coset extension -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

namespace Extension

variable {G H A : Type} [Group G] [Group H] [Group A] [Finite A]
  (L : Line H) (φ : H →* A) (hi : Function.Injective φ) (e : G ≃* H)

def entry : Row G where
  W := A
  incl := φ.comp e.toMonoidHom
  line := L.along φ hi

def split {χ : A →* ℂ} {a : A} (h : Double φ χ a) :
    {D : Refinement (some (entry L φ hi e)) // D.size = 2} := by
  let M := L.along φ hi
  have hc : Cut φ.range χ := ⟨h.sq,h.image,⟨a,h.odd⟩⟩
  have hmem : ∀ k, M.incl k ∈ φ.range := fun k ↦ ⟨L.incl k,rfl⟩
  let f := φ.rangeRestrict.comp e.toMonoidHom
  let D := (M.twoOrbits hc hmem a h.odd).restrict f
  exact ⟨⟨Bool,_,⟨D.matching⟩⟩,Fintype.card_bool⟩

def one (h : Function.Surjective φ) :
    {D : Refinement (some (entry L φ hi e)) //
      D.size = 1 ∧ Function.Surjective (entry L φ hi e).incl} :=
  ⟨Refinement.single _,Fintype.card_unit,h.comp e.surjective⟩

def first (I J : Type) [Fintype I] [Fintype J] :=
  (even I).subtype.prodMap (MonoidHom.id (SignedPerm J))

variable {I J : Type} [Fintype I] [Fintype J]

theorem first_double (i : I) :
    Double (first I J) (parity.comp (MonoidHom.fst _ _)) (SignedPerm.flip i,1) := by
  refine ⟨prod_inj (even _).subtype_injective Function.injective_id,
    fun g ↦ parity_sq g.1,?_,parity_flip i⟩
  intro g
  exact ⟨fun ⟨x,hx⟩ ↦ hx ▸ mem_even.mp x.1.prop,
    fun hg ↦ ⟨(⟨g.1,mem_even.mpr hg⟩,g.2),rfl⟩⟩

theorem first_surjective [IsEmpty I] : Function.Surjective (first I J) := by
  intro x
  have he : x.1 ∈ even I := mem_even.mpr (by simp [parity_apply])
  exact ⟨(⟨x.1,he⟩,x.2),rfl⟩

end Extension

end BMSZ.Counting.Cartans
