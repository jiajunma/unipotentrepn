import CombUnipotent.Cartans.QuatTransitivity

/-! # Real Weyl elements preserving a quaternionic allocation -/

noncomputable section

namespace BMSZ.Counting.CartanQ
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Sum Roots
variable {I J K V : Type} [Group V]

/-- Transfer each paired factor from the sum convention to the difference convention.
The same construction is used on the full compact block of C* and the
permutation block of D*. -/
def realMap (T : Type) (φ : V →* SignedPerm K) :
    H T × V →* SignedPerm (Axis T K) :=
  blocks.comp (((H T).subtype.comp (reorder T).toMonoidHom).prodMap φ)

theorem real_inj (T : Type) {φ : V →* SignedPerm K} (h : Function.Injective φ) :
    Function.Injective (realMap T φ) :=
  blocks_injective.comp (Cartans.prod_inj (Subtype.val_injective.comp (reorder T).injective) h)

abbrev FrameGroup (I J K : Type) := Cross (Doubled I) (Doubled J ⊕ K)

def glue (I J : Type) (φ : V →* SignedPerm K) :
    H I × H J × V →* FrameGroup I J K :=
  ((H I).subtype.comp (reorder I).toMonoidHom).prodMap (realMap J φ)

def merge (x : H I × H J × V) : H (I ⊕ J) × V :=
  ((reorder _).symm (joinPairs I J (reorder _ x.1,reorder _ x.2.1)),x.2.2)

theorem glue_eq (φ : V →* SignedPerm K) (x : H I × H J × V) :
    block (letters I J K) (glue I J φ x) = realMap _ φ (merge x) := by
  change _ = blocks ((reorder _ ((reorder _).symm _)).val,φ x.2.2)
  rw [MulEquiv.apply_symm_apply]
  refine SignedPerm.ext (Equiv.ext ?_) (funext ?_) <;> rintro (⟨_|_,_⟩|_) <;> rfl

theorem preserving (φ : V →* SignedPerm K) (p : H (I ⊕ J)) (a : V) :
    Wreath.Fixes (coloring (letters I J K)) (realMap _ φ (p,a)).π ↔
      ∃ g, joinPairs I J g = reorder _ p := by
  rw [joinPairs_range]
  have h (x : Doubled (I ⊕ J)) : coloring (letters I J K) (inl x) = x.1.isRight := by
    rcases x with ⟨_|_,_⟩ <;> rfl
  constructor
  · intro he i
    have hn := he (inl (i,false))
    change coloring _ (inl ((reorder _ p).val.π (i,false))) = _ at hn
    rwa [h,h,pair_index] at hn
  · intro he
    rintro (x|k)
    · change coloring _ (inl ((reorder _ p).val.π x)) = _
      rw [h,h,pair_index,he]
    · rfl

theorem returns (φ : V →* SignedPerm K) (x : FrameGroup I J K) (y : H (I ⊕ J) × V) :
    block (letters I J K) x = realMap _ φ y ↔
      ∃ z : H I × H J × V, glue I J φ z = x ∧ merge z = y := by
  constructor
  · intro h
    obtain ⟨⟨g,j⟩,hj⟩ := (preserving φ y.1 y.2).mp
      (by rw [Prod.mk.eta,← h]; exact block_fixes _ _)
    let z := ((reorder _).symm g, (reorder _).symm j, y.2)
    have hz : merge z = y := by
      simp only [merge,z,MulEquiv.apply_symm_apply,hj,MulEquiv.symm_apply_apply]
    exact ⟨z,block_inj _ ((glue_eq φ z).trans ((congrArg (realMap _ φ) hz).trans h.symm)),hz⟩
  · rintro ⟨z,rfl,rfl⟩
    exact glue_eq φ z

theorem stabilizer (I J : Type) (φ : V →* SignedPerm K) :
    (realMap (I ⊕ J) φ).range.comap (block (letters I J K)) = (glue I J φ).range := by
  ext x
  rw [Subgroup.mem_comap,MonoidHom.mem_range,MonoidHom.mem_range]
  exact ⟨fun ⟨y,h⟩ ↦ ((returns _ _ _).mp h.symm).imp fun _ hg ↦ hg.1,
    fun ⟨z,h⟩ ↦ ⟨merge z,by rw [← h,glue_eq]⟩⟩

end BMSZ.Counting.CartanQ
