import CombUnipotent.CountingProof.CartanPaired
import CombUnipotent.CountingProof.VolumeProduct

/-! # Joining the paired indices of the actual Cartan blocks
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open scoped Classical

variable {m n d : ℕ}

/-- Concatenate positive coordinates and their partners separately,
leaving the possible unpaired line in the second block. -/
def joinIndex (m n d : ℕ) : Paired m 0 ⊕ Paired n d ≃ Paired (m+n) d :=
  let e : (Fin m ⊕ Fin m) ⊕ (Fin n ⊕ Fin n) ≃ Fin (m+n) ⊕ Fin (m+n) :=
    (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)
  (Equiv.sumCongr (Equiv.sumEmpty (Fin m ⊕ Fin m) (Fin 0)) (Equiv.refl (Paired n d))).trans
    ((Equiv.sumAssoc _ _ (Fin d)).symm.trans (Equiv.sumCongr e (Equiv.refl (Fin d))))

theorem join_partner (i : Paired m 0 ⊕ Paired n d) :
    partner (joinIndex m n d i) = joinIndex m n d (Sum.map partner partner i) := by
  rcases i with (((i | i) | i) | ((i | i) | i))
  all_goals first | rfl | exact Fin.elim0 i

theorem join_weight (x : Fin m → ℤ) (y : Fin n → ℤ) (i : Paired m 0 ⊕ Paired n d) :
    pairedWeight (Fin.append x y) (joinIndex m n d i) =
      Sum.elim (pairedWeight x) (pairedWeight y) i := by
  rcases i with (((i | i) | i) | ((i | i) | i))
  · exact Fin.append_left x y i
  · exact congrArg Neg.neg (Fin.append_left x y i)
  · exact Fin.elim0 i
  · exact Fin.append_right x y i
  · exact congrArg Neg.neg (Fin.append_right x y i)
  · rfl

theorem join_coefficient (ε : ℂ) (i : Paired m 0 ⊕ Paired n d) :
    coefficient ε (joinIndex m n d i) = Sum.elim (coefficient ε) (coefficient ε) i := by
  rcases i with (((i | i) | i) | ((i | i) | i))
  all_goals first | rfl | exact Fin.elim0 i

theorem join_gram (ε : ℂ) (i j : Paired m 0 ⊕ Paired n d) :
    standardGram ε (joinIndex m n d i) (joinIndex m n d j) =
      Sum.elim (fun u ↦ Sum.elim (standardGram ε u) (fun _ ↦ 0) j)
        (fun v ↦ Sum.elim (fun _ ↦ 0) (standardGram ε v) j) i := by
  simp only [standardGram, join_partner, Equiv.apply_eq_iff_eq, join_coefficient]
  cases i <;> cases j <;> simp [standardGram]

variable {V W U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]

def joinBasis (a : Basis (Paired m 0) ℂ V) (b : Basis (Paired n d) ℂ W)
    (e : (V × W) ≃ₗ[ℂ] U) : Basis (Paired (m+n) d) ℂ U :=
  ((a.prod b).reindex (joinIndex m n d)).map e

theorem join_left (a : Basis (Paired m 0) ℂ V) (b : Basis (Paired n d) ℂ W)
    (e : (V × W) ≃ₗ[ℂ] U) (i : Paired m 0) :
    joinBasis a b e (joinIndex m n d (.inl i)) = e (a i, 0) := by
  simp [joinBasis]

theorem join_right (a : Basis (Paired m 0) ℂ V) (b : Basis (Paired n d) ℂ W)
    (e : (V × W) ≃ₗ[ℂ] U) (i : Paired n d) :
    joinBasis a b e (joinIndex m n d (.inr i)) = e (0, b i) := by
  simp [joinBasis]

end BMSZ.Counting.DualGroup
