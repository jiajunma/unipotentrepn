import CombUnipotent.Cartans.BStabilizer

/-! # The Cartan and integral Weyl embeddings on all seven blocks -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

open Roots Sum

variable {T A I J U V L S R : Type}

abbrev Axes (T A S R : Type) := Doubled T ⊕ ((S ⊕ R) ⊕ A)

def realIncl : RealWeyl T A S R →* SignedPerm (Axes T A S R) where
  toFun x := blocks (x.1.1.1.val,blocks (blocks (x.1.2,x.2),x.1.1.2))
  map_one' := by
    change blocks (1,blocks (blocks 1,1)) = _
    rw [map_one]
    change blocks (1,blocks 1) = _
    rw [map_one]
    exact map_one blocks
  map_mul' _ _ := by simp only [Prod.fst_mul,Prod.snd_mul,Subgroup.coe_mul,
    ← Prod.mk_mul_mk,map_mul]

theorem realIncl_injective :
    Function.Injective (realIncl (T := T) (A := A) (S := S) (R := R)) := by
  rintro ⟨⟨⟨a,b⟩,c⟩,d⟩ ⟨⟨⟨e,f⟩,g⟩,h⟩ he
  simp only [realIncl,MonoidHom.coe_mk,OneHom.coe_mk,blocks_injective.eq_iff,
    Prod.mk.injEq,Subtype.val_inj] at he
  rcases he with ⟨rfl,⟨rfl,rfl⟩,rfl⟩
  rfl

abbrev BadAxes (I U V : Type) := (Doubled I ⊕ U) ⊕ V
abbrev GoodAxes (J L S R : Type) := ((Doubled J ⊕ L) ⊕ S) ⊕ R

/-- Rearrange the Cartan order into the bad and good blocks of the integral Weyl group. -/
def letters (I J U V L S R : Type) :
    Axes (I ⊕ J) ((U ⊕ V) ⊕ L) S R ≃ BadAxes I U V ⊕ GoodAxes J L S R where
  toFun
    | .inl (.inl i,b) => inl (inl (inl (i,b)))
    | .inl (.inr j,b) => inr (inl (inl (inl (j,b))))
    | .inr (.inl (.inl s)) => inr (inl (inr s))
    | .inr (.inl (.inr r)) => inr (inr r)
    | .inr (.inr (.inl (.inl u))) => inl (inl (inr u))
    | .inr (.inr (.inl (.inr v))) => inl (inr v)
    | .inr (.inr (.inr l)) => inr (inl (inl (inr l)))
  invFun
    | .inl (.inl (.inl (i,b))) => inl (inl i,b)
    | .inl (.inl (.inr u)) => inr (inr (inl (inl u)))
    | .inl (.inr v) => inr (inr (inl (inr v)))
    | .inr (.inl (.inl (.inl (j,b)))) => inl (inr j,b)
    | .inr (.inl (.inl (.inr l))) => inr (inr (inr l))
    | .inr (.inl (.inr s)) => inr (inl (inl s))
    | .inr (.inr r) => inr (inl (inr r))
  left_inv := by rintro (⟨i|j,b⟩|((s|r)|((u|v)|l))) <;> rfl
  right_inv := by rintro (((⟨i,b⟩|u)|v)|(((⟨j,b⟩|l)|s)|r)) <;> rfl

/-- Signed inclusion of all the stabilizer factors after collecting the bad and good letters. -/
theorem factors_embed (x : Factors I J U V L S R) :
    rename (letters I J U V L S R) (realIncl (includeFactors x)) =
      blocks (blocks (blocks (x.1.1.1.val,x.1.1.2),x.1.2),
        blocks (blocks (blocks (x.2.1.1.1.val,permute x.2.1.1.2),x.2.1.2),x.2.2)) := by
  refine SignedPerm.ext (Equiv.ext fun i ↦ ?_) (funext fun i ↦ ?_)
  · obtain ⟨z,rfl⟩ := (letters I J U V L S R).surjective i
    rw [rename_perm]
    rcases z with ⟨i|j,b⟩|((s|r)|((u|v)|l)) <;> rfl
  · obtain ⟨z,rfl⟩ := (letters I J U V L S R).surjective i
    rw [rename_sign]
    rcases z with ⟨i|j,b⟩|((s|r)|((u|v)|l)) <;> rfl

end BMSZ.Counting.CartanB
