import CombUnipotent.Annihilator.SingularRelations
import CombUnipotent.Annihilator.SimpleSingular
import CombUnipotent.Annihilator.SimpleSigns
import CombUnipotent.Annihilator.VermaMonomials

/-! # Strings from a highest vector for the fixed negative generators -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


variable {ν : B.Weight} {M : Fibre D.U} {v : M.V}

theorem power_ne_zero (hk : PBW.relations M v = R.relations ν)
    (a : R.positive) (k : ℕ) : M.d (R.lower a ^ k) v ≠ 0 := by
  let s := Multiset.replicate k a
  have he : s.toList = List.replicate k a := by
    refine List.eq_replicate_iff.mpr ⟨by simp [s],?_⟩
    intro x hx
    exact (Multiset.mem_replicate.mp (Multiset.mem_toList.mp hx)).2
  have hu := (R.lower_independent hk).ne_zero s
  unfold lowerVector at hu
  rw [he,word,List.map_replicate,List.prod_replicate] at hu
  exact hu

end Flag.Roots
end BMSZ.Counting.Continuation.AV
