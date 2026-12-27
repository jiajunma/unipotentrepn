import CombUnipotent.Cartans.EvenOrientation
import CombUnipotent.Cartans.RealParameterCoset

/-! # The ordered compact block and the real weight-line basis in type D -/

noncomputable section

namespace BMSZ.Counting.CartanD.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Roots
open CartanB (realIncl)
open CartanB.Langlands (Axis N)

abbrev Merged (t s r : ℕ) (A : Type) := CartanSp.Space (Fin t) A (s+r)
def mergeCompact (s r : ℕ) : Fin s ⊕ Fin r ≃ Fin (s+r) ⊕ Fin 0 :=
  finSumFinEquiv.trans (Equiv.sumEmpty _ _).symm

def merge (t s r : ℕ) (A : Type) : Axis t s r A ≃ Merged t s r A :=
  sumCongr (Equiv.refl _) (sumCongr (mergeCompact s r) (Equiv.refl _))

variable {t s r : ℕ} {A B G : Type}
abbrev Merge (t s r : ℕ) (A : Type) := rename (merge t s r A).symm

theorem merge_plane (k : Fin s ⊕ Fin r) :
    merge t s r A (inr (inl k)) = CartanSp.compactAxis (finSumFinEquiv k) := rfl

theorem merge_blocks (a : SignedPerm (Fin s)) (b : SignedPerm (Fin r)) :
    rename (mergeCompact s r) (blocks (a,b)) =
      blocks (block finSumFinEquiv (a,b), (1 : SignedPerm (Fin 0))) := by
  refine SignedPerm.ext (Equiv.ext fun i ↦ ?_) (funext fun i ↦ ?_)
  · obtain ⟨j|k,rfl⟩ := (mergeCompact s r).surjective i <;> rw [rename_perm]
    · change inl (finSumFinEquiv (inl (a.π j))) =
        inl ((block finSumFinEquiv (a,b)).π (finSumFinEquiv (inl j)))
      rw [block_left]
    · change inl (finSumFinEquiv (inr (b.π k))) =
        inl ((block finSumFinEquiv (a,b)).π (finSumFinEquiv (inr k)))
      rw [block_right]
  · obtain ⟨j|k,rfl⟩ := (mergeCompact s r).surjective i <;> rw [rename_sign]
    · exact (block_sign_left _ _ _).symm
    · exact (block_sign_right _ _ _).symm

theorem rename_incl (g : N t s r A) : rename (merge t s r A) (realIncl g) = incl g := by
  change rename (merge t s r A)
    (blocks (g.1.1.1.val,blocks (blocks (g.1.2,g.2),g.1.1.2))) = _
  rw [merge,CartanB.rename_blocks,CartanB.rename_blocks,merge_blocks]
  rfl

theorem merge_incl (g : N t s r A) : Merge t s r A (incl g) = realIncl g := by
  rw [← rename_incl,Merge,rename_symm]

theorem merge_block (e : B ⊕ G ≃ Merged t s r A) (u : CartanSp.Cross B G) :
    Merge t s r A (block e u) = block (e.trans (merge t s r A).symm) u := by
  let m := (merge t s r A).symm
  refine SignedPerm.ext (Equiv.ext fun i ↦ ?_) (funext fun i ↦ ?_)
  · obtain ⟨k,rfl⟩ := (e.trans m).surjective i
    change (rename m (rename e (blocks u))).π (m (e k)) = (rename _ (blocks u)).π _
    rw [rename_perm,rename_perm,rename_perm,trans_apply]
  · obtain ⟨k,rfl⟩ := (e.trans m).surjective i
    change (rename m (rename e (blocks u))).ε (m (e k)) = (rename _ (blocks u)).ε _
    rw [rename_sign,rename_sign,rename_sign]

theorem merge_sign (q : SignedPerm (Merged t s r A)) (i : Axis t s r A) :
    CartanB.unitSign (Merge t s r A q) i = CartanB.unitSign q (merge t s r A i) := by
  apply Units.ext
  apply Int.cast_injective (α := ℂ)
  rw [CartanB.unitSign_val,CartanB.unitSign_val,Merge,← map_inv]
  rfl

theorem merge_half (e : B ⊕ G ≃ Merged t s r A) (q : SignedPerm (Merged t s r A))
    (i : Axis t s r A) :
    CartanB.residue (e.trans (merge t s r A).symm) (Merge t s r A q) i =
      CartanB.residue e q (merge t s r A i) := by
  change (e.symm (merge t s r A ((merge t s r A).symm
    (q.π.symm (merge t s r A i))))).isRight = _
  rw [apply_symm_apply]
  rfl

end BMSZ.Counting.CartanD.Langlands
