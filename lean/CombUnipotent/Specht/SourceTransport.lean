import CombUnipotent.Specht.Predecessors

/-! # Reindexing and regrouping adjacent signed blocks -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Paired Roots OAI.Saxl Sum

variable {I J K L : Type}

theorem block_rename (d : I ⊕ J ≃ L) (g : SignedPerm K)
    (x : SignedPerm I) (y : SignedPerm J) :
    rename ((sumAssoc K I J).trans (sumCongr (Equiv.refl K) d))
      (blocks (blocks (g,x),y)) = blocks (g,block d (x,y)) := by
  let f := (sumAssoc K I J).trans (sumCongr (Equiv.refl K) d)
  refine SignedPerm.ext (Equiv.ext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
    obtain ⟨(i|j)|l,rfl⟩ := f.surjective k
  all_goals
    first | rw [rename_perm] | rw [rename_sign]
    simp [f]

namespace Source
variable (S T : Source) (P Q : YoungDiagram)

theorem transport (e : S.K ≃ T.K) (u : S.G ≃ T.G)
    (h : ∀ x, rename e (S.incl x) = T.incl (u x)) (hc : ∀ x, S.χ x⁻¹ = T.χ (u x)⁻¹) :
    S.mult P Q = T.mult P Q := by
  have he : S.rank = T.rank := Fintype.card_congr e
  by_cases hd : P.card + Q.card = S.rank
  · let d := S.chart hd
    rw [mult_eq S _ _ d (part P) (part Q) (part_eq P) (part_eq Q),
      mult_eq T _ _ (d.trans e) (part P) (part Q) (part_eq P) (part_eq Q)]
    apply Nat.cast_injective (R := ℂ)
    rw [mean_mult,mean_mult]
    refine mean_equiv u fun x ↦ ?_
    rw [← h,hc,label,label,bi_rename]
  · rw [mult_zero S _ _ hd,mult_zero T _ _ (he ▸ hd)]

variable {z : ℕ} (col : Bool) (r : Fin (z+1))

def two (col : Bool) (a b : ℕ) := (S.append col false a).append col true b

def splitBlock (col : Bool) (r : Fin (z+1)) : Source where
  K := S.K ⊕ Fin z
  G := S.G × (SignedPerm (Fin (z-r.val)) × SignedPerm (Fin r.val))
  incl := (join S.incl (MonoidHom.id (SignedPerm (Fin z)))).comp
    ((MonoidHom.id S.G).prodMap (block (cuts r)))
  χ := pairChar S.χ (cutChar col r)

theorem regroup :
    (S.two col (z-r.val) r.val).mult P Q = (S.splitBlock col r).mult P Q := by
  refine transport _ _ P Q ((sumAssoc _ _ _).trans (sumCongr (Equiv.refl _) (cuts r)))
    (prodAssoc _ _ _) ?_ ?_
  · rintro ⟨⟨g,x⟩,y⟩
    exact block_rename (cuts r) (S.incl g) x y
  · rintro ⟨⟨g,x⟩,y⟩
    exact mul_assoc (S.χ g⁻¹) (factor col false x⁻¹) (factor col true y⁻¹)

theorem ordinary_sum (z : ℕ) :
    (S.ordinaryBlock col z).mult P Q =
    ∑ r : Fin (z+1), (S.two col (z-r.val) r.val).mult P Q := by
  simp_rw [regroup]
  by_cases h : P.card + Q.card = (S.ordinaryBlock col z).rank
  · let e := (S.ordinaryBlock col z).chart h
    have ht (r : Fin (z+1)) := mult_eq (S.splitBlock col r) P Q e (part P) (part Q)
      (part_eq P) (part_eq Q)
    rw [mult_eq _ _ _ e (part P) (part Q) (part_eq P) (part_eq Q)]
    simp_rw [ht]
    exact cut_branch col (join S.incl (MonoidHom.id (SignedPerm (Fin z)))) S.χ
      (label e (part P) (part Q))
  · rw [mult_zero _ _ _ h]
    symm
    exact sum_eq_zero fun r _ ↦ mult_zero _ _ _ h

end Source

end BMSZ.Counting.Wreath
