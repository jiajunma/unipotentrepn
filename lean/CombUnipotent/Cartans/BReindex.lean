import CombUnipotent.Cartans.BCharacter

/-! # Naturality of the real action under reindexing the pairs and split slots -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

open Sum Roots

variable {T A S R I J : Type} {s r : ℕ}

/-- Preserve the bit within a complex pair. -/
abbrev doubleMap (p : T ≃ I) := p.prodCongr (Equiv.refl Bool)

abbrev axisMap (S R : Type) (p : T ≃ I) (q : A ≃ J) : Axes T A S R ≃ Axes I J S R :=
  Equiv.sumCongr (doubleMap p) (Equiv.sumCongr (Equiv.refl _) q)

def movePairs (p : T ≃ I) (x : H T) : H I := by
  refine ⟨rename (doubleMap p) x.val,mem_H.mpr ⟨⟨p.permCongr (onPairs T x),?_⟩,?_⟩⟩
  · intro j
    obtain ⟨⟨i,b⟩,rfl⟩ := (doubleMap p).surjective j
    rw [rename_perm]
    simp [doubleMap,pair_index]
  · intro j
    obtain ⟨⟨i,b⟩,rfl⟩ := (doubleMap p).surjective j
    rw [rename_sign]
    change _ = (rename (doubleMap p) x.val).ε (doubleMap p (i,false))
    rw [rename_sign]
    exact (mem_H.mp x.property).2 _

theorem movePairs_apply (p : T ≃ I) (x : H T) (i : T) :
    onPairs I (movePairs p x) (p i) = p (onPairs T x i) := by
  have he := pair_index (movePairs p x) (doubleMap p (i,false))
  change ((rename (doubleMap p) x.val).π _).1 = _ at he
  rw [rename_perm] at he
  simp [doubleMap,pair_index] at he
  exact he.symm

def moveReal (p : T ≃ I) (q : A ≃ J) (x : RealWeyl T A S R) : RealWeyl I J S R :=
  (((movePairs p x.1.1.1,rename q x.1.1.2),x.1.2),x.2)

theorem moveReal_surjective (p : T ≃ I) (q : A ≃ J) :
    Function.Surjective (moveReal (S := S) (R := R) p q) := by
  intro y
  exact ⟨moveReal p.symm q.symm y,Prod.ext (Prod.ext (Prod.ext
    (Subtype.ext (rename_symm (doubleMap p).symm y.1.1.1.val)) (rename_symm q.symm y.1.1.2))
    rfl) rfl⟩

theorem rename_blocks (p : T ≃ I) (q : A ≃ J) (x : SignedPerm T) (y : SignedPerm A) :
    rename (Equiv.sumCongr p q) (blocks (x,y)) = blocks (rename p x,rename q y) := by
  refine SignedPerm.ext (Equiv.ext fun k ↦ ?_) (funext fun k ↦ ?_)
  · obtain ⟨i|j,rfl⟩ := (Equiv.sumCongr p q).surjective k <;>
      rw [rename_perm] <;> simp
  · obtain ⟨i|j,rfl⟩ := (Equiv.sumCongr p q).surjective k <;>
      rw [rename_sign] <;> simp

theorem moveReal_incl (p : T ≃ I) (q : A ≃ J) (x : RealWeyl T A S R) :
    realIncl (moveReal p q x) = rename (axisMap S R p q) (realIncl x) := by
  change _ = rename (Equiv.sumCongr (doubleMap p) (Equiv.sumCongr (Equiv.refl _) q))
    (blocks (x.1.1.1.val,blocks (blocks (x.1.2,x.2),x.1.1.2)))
  rw [rename_blocks,rename_blocks]
  rfl

theorem moveReal_sign [Fintype T] [Fintype I] (p : T ≃ I) (q : A ≃ J)
    (x : RealWeyl T A (Fin s) (Fin r)) :
    imaginary (moveReal p q x) = imaginary x := by
  simp only [imaginary]
  congr 1
  rw [← p.prod_comp (fun i ↦ (moveReal p q x).1.1.1.val.ε (i,false))]
  exact prod_congr rfl fun i _ ↦ rename_sign (doubleMap p) x.1.1.1.val (i,false)

namespace Assignment

theorem reindex_injective (p : T ≃ I) (q : A ≃ J) :
    Function.Injective (fun x : Assignment T A ↦ x.reindex p.symm q.symm) := by
  intro x y h
  apply Assignment.ext
  · funext i
    simpa [reindex] using congrFun (congrArg pairs h) (p i)
  · funext i
    simpa [reindex] using congrFun (congrArg split h) (q i)

theorem reindex_smul (p : T ≃ I) (q : A ≃ J) (x : RealWeyl T A S R) (v : Assignment T A) :
    (x • v).reindex p.symm q.symm = moveReal p q x • v.reindex p.symm q.symm := by
  apply Assignment.ext
  · funext i
    obtain ⟨j,rfl⟩ := p.surjective i
    obtain ⟨k,rfl⟩ := (onPairs _ x.1.1.1).surjective j
    have he := pairs_image (moveReal p q x) (v.reindex p.symm q.symm) (p k)
    change (moveReal p q x • v.reindex p.symm q.symm).pairs (onPairs _ (movePairs p x.1.1.1) (p k)) = _ at he
    rw [movePairs_apply] at he
    rw [he]
    simp [reindex,pairs_image]
  · funext i
    obtain ⟨j,rfl⟩ := q.surjective i
    obtain ⟨k,rfl⟩ := x.1.1.2.π.surjective j
    have he := split_image (moveReal p q x) (v.reindex p.symm q.symm) (q k)
    change (moveReal p q x • v.reindex p.symm q.symm).split ((rename q x.1.1.2).π (q k)) = SplitSlot.turn ((rename q x.1.1.2).ε (q k)) _ at he
    rw [rename_perm,rename_sign] at he
    rw [he]
    simp [reindex,split_image]

theorem reindex_goodAt (p : T ≃ I) (q : A ≃ J) (v : Assignment T A) (i : Axes T A S R) :
    (v.reindex p.symm q.symm).goodAt (axisMap S R p q i) = v.goodAt i := by
  rcases i with ⟨i,b⟩|(a|j) <;> simp [goodAt,axisMap,doubleMap,reindex]

end Assignment

end BMSZ.Counting.CartanB
