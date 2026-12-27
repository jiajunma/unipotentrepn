import CombUnipotent.Cartans.SpStabilizer

/-! # Actual signed embeddings in the printed symplectic block orders -/

noncomputable section

namespace BMSZ.Counting.CartanSp
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB
open scoped Classical

open Sum

variable {t u c d l k : ℕ}

abbrev LayoutAxes (t u c d l k : ℕ) :=
  Space (Fin t ⊕ Fin u) ((Fin c ⊕ Fin d) ⊕ Fin l) k

abbrev CBad (u l : ℕ) := Doubled (Fin u) ⊕ Fin l
abbrev CGood (t k c d : ℕ) := ((Doubled (Fin t) ⊕ Fin k) ⊕ Fin c) ⊕ Fin d
abbrev MBad (t c d : ℕ) := (Doubled (Fin t) ⊕ Fin c) ⊕ Fin d
abbrev MGood (u k l : ℕ) := (Doubled (Fin u) ⊕ Fin k) ⊕ Fin l

def lettersC (t u c d l k : ℕ) :
    CBad u l ⊕ CGood t k c d ≃ LayoutAxes t u c d l k where
  toFun
    | .inl (.inl (j,b)) => inl (inr j,b)
    | .inl (.inr y) => inr (inr (inr y))
    | .inr (.inl (.inl (.inl (i,b)))) => inl (inl i,b)
    | .inr (.inl (.inl (.inr a))) => inr (inl (inl a))
    | .inr (.inl (.inr x)) => inr (inr (inl (inl x)))
    | .inr (.inr x) => inr (inr (inl (inr x)))
  invFun
    | .inl (.inl i,b) => inr (inl (inl (inl (i,b))))
    | .inl (.inr j,b) => inl (inl (j,b))
    | .inr (.inl (.inl a)) => inr (inl (inl (inr a)))
    | .inr (.inl (.inr a)) => Fin.elim0 a
    | .inr (.inr (.inl (.inl x))) => inr (inl (inr x))
    | .inr (.inr (.inl (.inr x))) => inr (inr x)
    | .inr (.inr (.inr y)) => inl (inr y)
  left_inv := by rintro ((⟨j,b⟩|y)|(((⟨i,b⟩|a)|x)|z)) <;> rfl
  right_inv := by
    rintro (⟨i|j,b⟩|((a|e)|((x|z)|y))) <;> first | rfl | exact Fin.elim0 e

def lettersM (t u c d l k : ℕ) :
    MBad t c d ⊕ MGood u k l ≃ LayoutAxes t u c d l k where
  toFun
    | .inl (.inl (.inl (i,b))) => inl (inl i,b)
    | .inl (.inl (.inr x)) => inr (inr (inl (inl x)))
    | .inl (.inr x) => inr (inr (inl (inr x)))
    | .inr (.inl (.inl (j,b))) => inl (inr j,b)
    | .inr (.inl (.inr a)) => inr (inl (inl a))
    | .inr (.inr y) => inr (inr (inr y))
  invFun
    | .inl (.inl i,b) => inl (inl (inl (i,b)))
    | .inl (.inr j,b) => inr (inl (inl (j,b)))
    | .inr (.inl (.inl a)) => inr (inl (inr a))
    | .inr (.inl (.inr a)) => Fin.elim0 a
    | .inr (.inr (.inl (.inl x))) => inl (inl (inr x))
    | .inr (.inr (.inl (.inr x))) => inl (inr x)
    | .inr (.inr (.inr y)) => inr (inr y)
  left_inv := by rintro (((⟨i,b⟩|x)|z)|((⟨j,b⟩|a)|y)) <;> rfl
  right_inv := by
    rintro (⟨i|j,b⟩|((a|e)|((x|z)|y))) <;> first | rfl | exact Fin.elim0 e

def standardC (t u c d l k : ℕ) : ParameterFrame false (lettersC t u c d l k) where
  chart := 1
  data := base _ _ _ _ _
  compatible := by rintro ((⟨j,b⟩|y)|(((⟨i,b⟩|a)|x)|z)) <;> rfl

def standardM (t u c d l k : ℕ) : ParameterFrame true (lettersM t u c d l k) where
  chart := 1
  data := base _ _ _ _ _
  compatible := by rintro (((⟨i,b⟩|x)|z)|((⟨j,b⟩|a)|y)) <;> rfl

theorem embed_C (x : (BadC u l).G × (GoodC t k c d).G) :
    block (lettersC t u c d l k) ((BadC u l).incl x.1,(GoodC t k c d).incl x.2) =
      includeNormal (merge (blocksC t u c d l k x)) := by
  refine SignedPerm.ext (Equiv.ext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    obtain ⟨j,rfl⟩ := (lettersC t u c d l k).surjective i
  · change (rename _ _).π _ = _
    rw [rename_perm]
    rcases j with (⟨j,b⟩|y)|(((⟨i,b⟩|a)|x)|z) <;> rfl
  · change (rename _ _).ε _ = _
    rw [rename_sign]
    rcases j with (⟨j,b⟩|y)|(((⟨i,b⟩|a)|x)|z) <;> rfl

theorem embed_M (x : (BadM t c d).G × (GoodM u k l).G) :
    block (lettersM t u c d l k) ((BadM t c d).incl x.1,(GoodM u k l).incl x.2) =
      includeNormal (merge (blocksM t u c d l k x)) := by
  refine SignedPerm.ext (Equiv.ext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    obtain ⟨j,rfl⟩ := (lettersM t u c d l k).surjective i
  · change (rename _ _).π _ = _
    rw [rename_perm]
    rcases j with ((⟨i,b⟩|x)|z)|((⟨j,b⟩|a)|y) <;> rfl
  · change (rename _ _).ε _ = _
    rw [rename_sign]
    rcases j with ((⟨i,b⟩|x)|z)|((⟨j,b⟩|a)|y) <;> rfl

end BMSZ.Counting.CartanSp
