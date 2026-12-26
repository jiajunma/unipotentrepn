import CombUnipotent.CountingProof.RootReflections

/-! # Block embeddings for signed permutations -/

noncomputable section

namespace BMSZ.Counting.Roots
open Equiv SignedPerm
open scoped Classical
variable {I J : Type}

open Dynkin Sum

def blocks : SignedPerm I × SignedPerm J →* SignedPerm (I ⊕ J) where
  toFun p :=
    { π := Perm.sumCongr p.1.π p.2.π
      ε := Sum.elim p.1.ε p.2.ε
      sq := fun i ↦ by cases i <;> exact SignedPerm.sq _ _ }
  map_one' := by
    refine SignedPerm.ext (Equiv.ext ?_) (funext ?_) <;> intro i <;> cases i <;> rfl
  map_mul' u v := by
    refine SignedPerm.ext (Equiv.ext ?_) (funext ?_) <;> intro i <;> cases i <;> rfl

@[simp] theorem π_left (g : SignedPerm I) (h : SignedPerm J) (i : I) :
    (blocks (g,h)).π (inl i) = inl (g.π i) := rfl
@[simp] theorem π_right (g : SignedPerm I) (h : SignedPerm J) (j : J) :
    (blocks (g,h)).π (inr j) = inr (h.π j) := rfl
@[simp] theorem ε_left (g : SignedPerm I) (h : SignedPerm J) (i : I) :
    (blocks (g,h)).ε (inl i) = g.ε i := rfl
@[simp] theorem ε_right (g : SignedPerm I) (h : SignedPerm J) (j : J) :
    (blocks (g,h)).ε (inr j) = h.ε j := rfl

theorem blocks_injective : Function.Injective (blocks (I := I) (J := J)) := by
  rintro ⟨g,h⟩ ⟨a,b⟩ he
  refine Prod.ext (SignedPerm.ext (Equiv.ext fun i ↦ ?_) (funext fun i ↦ ?_))
    (SignedPerm.ext (Equiv.ext fun j ↦ ?_) (funext fun j ↦ ?_))
  · exact inl.inj (show inl (g.π i) = (inl (a.π i) : I ⊕ J) from
      congrArg (fun u ↦ u.π (inl i)) he)
  · exact congrArg (fun u ↦ u.ε (inl i)) he
  · exact inr.inj (show inr (h.π j) = (inr (b.π j) : I ⊕ J) from
      congrArg (fun u ↦ u.π (inr j)) he)
  · exact congrArg (fun u ↦ u.ε (inr j)) he

theorem blocks_parity [Fintype I] [Fintype J] (g : SignedPerm I) (h : SignedPerm J) :
    parity (blocks (g,h)) = parity g * parity h := Fintype.prod_sum_type _

theorem blocks_permute (p : Perm I) (q : Perm J) :
    blocks (permute p,permute q) = permute (Perm.sumCongr p q) :=
  SignedPerm.ext rfl (funext fun i ↦ by cases i <;> rfl)

def left (J : Type) : SignedPerm I →* SignedPerm (I ⊕ J) :=
  blocks.comp (MonoidHom.inl _ _)
def right (I : Type) : SignedPerm J →* SignedPerm (I ⊕ J) :=
  blocks.comp (MonoidHom.inr _ _)

theorem blocks_eq (g : SignedPerm I) (h : SignedPerm J) :
    blocks (g,h) = left J g * right I h := by
  change _ = blocks (g,1) * blocks (1,h)
  rw [← map_mul]
  simp

variable [DecidableEq I] [DecidableEq J]

@[simp] theorem left_swap (i j : I) :
    left J (permute (swap i j)) = permute (swap (inl i) (inl j)) := by
  change blocks (_,1) = _
  refine SignedPerm.ext (Equiv.ext ?_) (funext ?_)
  · rintro (k|k) <;> simp [swap_apply_def,apply_ite Sum.inl]
  · rintro (k|k) <;> simp

@[simp] theorem right_swap (i j : J) :
    right I (permute (swap i j)) = permute (swap (inr i) (inr j)) := by
  change blocks (1,_) = _
  refine SignedPerm.ext (Equiv.ext ?_) (funext ?_)
  · rintro (k|k) <;> simp [swap_apply_def,apply_ite Sum.inr]
  · rintro (k|k) <;> simp

@[simp] theorem left_flip (i : I) :
    left J (SignedPerm.flip i) = SignedPerm.flip (inl i) := by
  change blocks (_,1) = _
  refine SignedPerm.ext (Equiv.ext ?_) (funext ?_)
  · rintro (k|k) <;> rfl
  · rintro (k|k) <;> simp [SignedPerm.flip]

@[simp] theorem right_flip (i : J) :
    right I (SignedPerm.flip i) = SignedPerm.flip (inr i) := by
  change blocks (1,_) = _
  refine SignedPerm.ext (Equiv.ext ?_) (funext ?_)
  · rintro (k|k) <;> rfl
  · rintro (k|k) <;> simp [SignedPerm.flip]

@[simp] theorem left_plus (i j : I) : left J (plus i j) = plus (inl i) (inl j) := by
  simp [plus]

@[simp] theorem right_plus (i j : J) : right I (plus i j) = plus (inr i) (inr j) := by
  simp [plus]

end BMSZ.Counting.Roots
