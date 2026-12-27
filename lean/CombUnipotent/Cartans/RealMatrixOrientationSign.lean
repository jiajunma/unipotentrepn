import CombUnipotent.Cartans.RealMatrixEvenNormalizer
import CombUnipotent.Cartans.RealMatrixAllCartans

/-! # When the orthogonal normalizer contains a determinant-minus-one element -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeDModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Roots CartanB Lines
open CartanB.Langlands (N)
variable {t s r a : ℕ} {A : Type}

theorem sign_blocks [Fintype A] (g : N t s r A) :
    parity (CartanD.incl g) = parity g.1.2 * parity g.2 * parity g.1.1.2 := by
  rw [CartanD.det_incl]
  change parity (blocks (g.1.1.1.val,blocks (blocks (g.1.2,g.2),g.1.1.2))) = _
  rw [blocks_parity,mem_even.mp (H_le g.1.1.1.property),one_mul,blocks_parity,blocks_parity]

theorem sign_negative (t s r a : ℕ) :
    (∃ g : N t s r (Fin a), parity (CartanD.incl g) = -1) ↔ 0 < s+r+a := by
  constructor
  · rintro ⟨g,hg⟩
    by_contra hn
    obtain rfl : s = 0 := by omega
    obtain rfl : r = 0 := by omega
    obtain rfl : a = 0 := by omega
    rw [sign_blocks] at hg
    norm_num [parity_apply] at hg
  · intro hn
    by_cases hs : 0 < s
    · exact ⟨((1,SignedPerm.flip ⟨0,hs⟩),1),by erw [sign_blocks]; simp⟩
    by_cases hr : 0 < r
    · exact ⟨(1,SignedPerm.flip ⟨0,hr⟩),by erw [sign_blocks]; simp⟩
    exact ⟨(((1,SignedPerm.flip (⟨0,by omega⟩ : Fin a)),1),1),by erw [sign_blocks]; simp⟩

theorem negative_matrix (t s r a : ℕ) :
    (∃ M : Mat t s r (Fin a), orthogonal M ∧ Normalizes M ∧ M.det = -1) ↔ 0 < s+r+a := by
  rw [← sign_negative t]
  constructor
  · rintro ⟨M,ho,hn,hd⟩
    obtain ⟨⟨g,z⟩,rfl,_⟩ := (normalizer M).mp ⟨ho,hn⟩
    exact ⟨g,(representative_det g z).symm.trans hd⟩
  · rintro ⟨g,hg⟩
    exact ⟨_,representative_orthogonal g 1,representative_normalizes g 1,
      (representative_det g 1).trans hg⟩

end BMSZ.Counting.RealMatrix.TypeDModel
