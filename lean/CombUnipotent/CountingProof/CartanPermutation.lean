import CombUnipotent.CountingProof.CartanFlip
import CombUnipotent.CountingProof.SignedInduction
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Basis.SMul

/-! # Simultaneous permutation of the two halves of a paired basis
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open SignedPerm Roots
open scoped Classical

variable {n d : ℕ} {ε : ℂ}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Equal permutations on the two halves, fixing every residual index. -/
def permutePairs (p : Equiv.Perm (Fin n)) : Equiv.Perm (Paired n d) :=
  Equiv.sumCongr (Equiv.sumCongr p p) (Equiv.refl _)

theorem permutePairs_gram (p : Equiv.Perm (Fin n)) (i j : Paired n d) :
    standardGram ε (permutePairs p i) (permutePairs p j) = standardGram ε i j := by
  have hp : partner (permutePairs p i) = permutePairs p (partner i) := by
    rcases i with ((i|i)|i) <;> rfl
  have he : coefficient ε (permutePairs p i) = coefficient ε i := by
    rcases i with ((i|i)|i) <;> rfl
  simp only [standardGram, hp, (permutePairs p).injective.eq_iff, he]

theorem permutePairs_det (p : Equiv.Perm (Fin n)) (b : Basis (Paired n d) ℂ V) :
    b.det (b.reindex (permutePairs p).symm) = 1 := by
  have hp : Equiv.Perm.sign (permutePairs (d := d) p) = 1 := by
    change Equiv.Perm.sign (Equiv.sumCongr (Equiv.sumCongr p p) (1 : Equiv.Perm (Fin d))) = 1
    rw [Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_sumCongr, map_one, mul_one]
    simp
  have he : ⇑(b.reindex (permutePairs p).symm) = ⇑b ∘ permutePairs p := by
    funext i
    rw [Basis.reindex_apply, Equiv.symm_symm]
    rfl
  rw [he, AlternatingMap.map_perm, hp, one_smul, b.det_self]

theorem permutePairs_weight (p : Equiv.Perm (Fin n)) {x y : Fin n → ℤ}
    (h : Sends (permute p) x y) (i : Paired n d) :
    pairedWeight y (permutePairs p i) = pairedWeight x i := by
  have he (k : Fin n) : y (p k) = x k := by
    have : (y (p k) : ℂ) = x k := by simpa using h k
    exact_mod_cast this
  rcases i with ((i|i)|i)
  · exact he i
  · exact congrArg Neg.neg (he i)
  · rfl

end BMSZ.Counting.DualGroup
