import CombUnipotent.Cartans.RealParameterDMerge
import CombUnipotent.Cartans.RealParameterDRoots
import CombUnipotent.Cartans.SpTranslation

/-! # Type D period constraints on the full matrix Cartan -/

noncomputable section

namespace BMSZ.Counting.CartanD.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
open CartanB.Langlands (Axis N)
open CartanSp (halfOf Admissible compactAxis)
open CartanB (unitSign Directions lattice)
variable {t s r n : ℕ} {A B G : Type}

def order (e : B ⊕ G ≃ Merged t s r A) := e.trans (merge t s r A).symm

variable (e : B ⊕ G ≃ Merged t s r A) (o : Axis t s r A ≃ Fin n)
  (q : SignedPerm (Merged t s r A))

def ξ := lattice (order e) (Merge t s r A q)

def half (i : Axis t s r A) := halfOf false e q (merge t s r A i)

theorem half_eq (i : Axis t s r A) :
    half e q i = (CartanB.residue (order e) (Merge t s r A q) i == false) := by
  rw [order,merge_half]
  rfl

/-- Type D has half-integral coordinates in the first source block.
It has no short roots. -/
def base := Directions.twiceWeight (half e q) (unitSign (Merge t s r A q)) 0 +
  delta o (Merge t s r A q)

variable [Fintype A]

theorem admissible :
    Periodic (base e o q) ↔ Admissible false (halfOf false e q) := by
  let z := unitSign (Merge t s r A q)
  have hv (i : Axis t s r A) :
      Even (Directions.twiceWeight (half e q) z 0 i) ↔ half e q i = false := by
    unfold Directions.twiceWeight
    rw [Int.even_add]
    rcases Int.units_eq_one_or (z i) with h|h <;> cases half e q i <;> norm_num [h]
  rw [base,CartanB.Langlands.periods,Directions.Periods,Admissible]
  apply and_congr
  · apply forall_congr'
    intro j
    simp only [Pi.add_apply]
    have he : Even (delta o (Merge t s r A q) (inl (j,false)) +
        delta o (Merge t s r A q) (inl (j,true))) := ⟨delta o (Merge t s r A q) (inl (j,false)),rfl⟩
    rw [add_add_add_comm,Int.even_add,iff_true_intro he,iff_true,Int.even_add,hv,hv]
    change (_ ↔ _) ↔ half e q (inl (j,false)) = half e q (inl (j,true))
    cases half e q (inl (j,false)) <;> cases half e q (inl (j,true)) <;> simp
  · rw [(finSumFinEquiv (m := s) (n := r)).surjective.forall]
    apply forall_congr'
    intro j
    rw [Pi.add_apply,Int.even_add,hv,delta,iff_true_intro (plane_even o (Merge t s r A q) j),
      iff_true]
    rfl

end BMSZ.Counting.CartanD.Langlands
