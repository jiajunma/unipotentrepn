import CombUnipotent.Cartans.RealMatrixSOOrbits
import CombUnipotent.Cartans.RealMatrixEvenConjugation
import CombUnipotent.Orbit.TopChange

/-! # The order of weight lines for the preferred orthogonal flag -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeDModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Change Regular Lines
open CartanB.Langlands (Axis N)
open CartanD.Langlands
variable {t s r n : ℕ} {A B G : Type}

def slot : Fin n × Bool → Fin (2*n)
  | (i,false) => ⟨i.val,by omega⟩
  | (i,true) => ⟨2*n-1-i.val,by omega⟩

theorem slot_bijective : Function.Bijective (slot (n := n)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨i,_|_⟩ ⟨j,_|_⟩ h <;> simp [slot,Fin.ext_iff] at h ⊢ <;> omega
  · simp [mul_comm]

def slots (o : Axis t s r A ≃ Fin n) : LinesOf t s r A ≃ Fin (2*n) :=
  (prodCongr o (Equiv.refl _)).trans (Equiv.ofBijective _ slot_bijective)

theorem reverse (o : Axis t s r A ≃ Fin n) (i : LinesOf t s r A) :
    slots o (Paired.swap _ i) = (slots o i).rev := by
  change slot (o i.1,!i.2) = (slot (o i.1,i.2)).rev
  rcases i with ⟨i,_|_⟩ <;> simp [slot,Fin.ext_iff,Fin.val_rev] <;> omega

def lines (o : Axis t s r A ≃ Fin n) (q : SignedPerm (Merged t s r A)) :
    Fin (2*n) ≃ LinesOf t s r A :=
  (slots o).symm.trans (onLines (Merge t s r A q))

theorem reverse_line (o : Axis t s r A ≃ Fin n) (q : SignedPerm (Merged t s r A))
    (i : Fin (2*n)) : lines o q i.rev = Paired.swap _ (lines o q i) := by
  obtain ⟨j,rfl⟩ := (slots o).surjective i
  rw [← reverse]
  simp only [lines,Equiv.trans_apply,Equiv.symm_apply_apply]
  exact onLines_paired _ _

end BMSZ.Counting.RealMatrix.TypeDModel
