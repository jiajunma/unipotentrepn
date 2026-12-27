import CombUnipotent.Cartans.BPairBlocks
import CombUnipotent.Cartans.BSplitBlocks

/-! # The stabilizer on the standard type B parameter -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

variable {I J U V L S R : Type}

/-- Domain of the two inducing groups in §8.2, in the order used for the two sources. -/
abbrev Factors (I J U V L S R : Type) :=
  ((H I × SignedPerm U) × SignedPerm V) ×
  (((H J × Perm L) × SignedPerm S) × SignedPerm R)

abbrev Grouped (I J U V L S R : Type) := RealWeyl (I ⊕ J) ((U ⊕ V) ⊕ L) S R

def includeFactors : Factors I J U V L S R →* Grouped I J U V L S R where
  toFun x := (((joinPairs _ _ (x.1.1.1,x.2.1.1.1),
      joinSplit _ _ _ ((x.1.1.2,x.1.2),x.2.1.1.2)),x.2.1.2),x.2.2)
  map_one' := by
    change (((joinPairs _ _ 1,joinSplit _ _ _ 1),1),1) = _
    rw [map_one,map_one]
    rfl
  map_mul' x y := by
    change (((joinPairs _ _ ((x.1.1.1,x.2.1.1.1) * (y.1.1.1,y.2.1.1.1)),
        joinSplit _ _ _ (((x.1.1.2,x.1.2),x.2.1.1.2) * ((y.1.1.2,y.1.2),y.2.1.1.2))),
      x.2.1.2 * y.2.1.2),x.2.2 * y.2.2) = _
    rw [map_mul,map_mul]
    rfl

theorem includeFactors_injective :
    Function.Injective (includeFactors (I := I) (J := J) (U := U) (V := V)
      (L := L) (S := S) (R := R)) := by
  rintro ⟨⟨⟨a,b⟩,c⟩,⟨⟨⟨d,e⟩,f⟩,g⟩⟩ ⟨⟨⟨h,i⟩,j⟩,⟨⟨⟨k,l⟩,m⟩,n⟩⟩ he
  simp only [includeFactors,MonoidHom.coe_mk,OneHom.coe_mk,Prod.mk.injEq,
    joinPairs_injective.eq_iff,joinSplit_injective.eq_iff] at he
  rcases he with ⟨⟨⟨⟨rfl,rfl⟩,⟨⟨rfl,rfl⟩,rfl⟩⟩,rfl⟩,rfl⟩
  rfl

theorem fixes_base (g : Grouped I J U V L S R) :
    g • base I J U V L = base I J U V L ↔
      (∀ i, (onPairs _ g.1.1.1 i).isRight = i.isRight) ∧
      Split.act g.1.1.2 (baseSplit U V L) = baseSplit U V L := by
  have h (i : I ⊕ J) : (base I J U V L).pairs i = i.isRight := by cases i <;> rfl
  constructor
  · intro he
    refine ⟨fun i ↦ ?_,congrArg Assignment.split he⟩
    rw [← h,← h,← he,Assignment.pairs_image,he]
  · rintro ⟨hp,hq⟩
    refine Assignment.ext (funext fun i ↦ ?_) hq
    obtain ⟨j,rfl⟩ := (onPairs _ g.1.1.1).surjective i
    rw [Assignment.pairs_image,h,h,hp]

/-- In all ranks, including zero, no sign changes survive on the good split part. -/
theorem stabilizer (I J U V L S R : Type) :
    (includeFactors (I := I) (J := J) (U := U) (V := V)
      (L := L) (S := S) (R := R)).range =
      MulAction.stabilizer (Grouped I J U V L S R) (base I J U V L) := by
  ext g
  rw [MonoidHom.mem_range,MulAction.mem_stabilizer_iff,fixes_base,
    ← joinPairs_range,← joinSplit_range]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨⟨(x.1.1.1,x.2.1.1.1),rfl⟩,⟨((x.1.1.2,x.1.2),x.2.1.1.2),rfl⟩⟩
  · rintro ⟨⟨⟨a,b⟩,he⟩,⟨⟨⟨c,d⟩,e⟩,hf⟩⟩
    exact ⟨(((a,c),d),(((b,e),g.1.2),g.2)),Prod.ext (Prod.ext (Prod.ext he hf) rfl) rfl⟩

def stabilizerEquiv (I J U V L S R : Type) :
    Factors I J U V L S R ≃* MulAction.stabilizer (Grouped I J U V L S R) (base I J U V L) :=
  (MonoidHom.ofInjective includeFactors_injective).trans
    (MulEquiv.subgroupCongr (stabilizer ..))

end BMSZ.Counting.CartanB
