import CombUnipotent.Annihilator.RootGeometry
import CombUnipotent.Annihilator.Integral

/-! # The largest admissible lattice -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

def allIntegral : AddSubgroup B.Weight where
  carrier := R.weightGroup
  zero_mem' := fun _ _ ↦ ⟨0,by simp⟩
  add_mem' := by
    intro x y hx hy a ha
    obtain ⟨m,hm⟩ := hx a ha
    obtain ⟨n,hn⟩ := hy a ha
    exact ⟨m+n,by rw [LinearMap.add_apply,hm,hn,Int.cast_add]⟩
  neg_mem' := by
    intro x hx a ha
    obtain ⟨m,hm⟩ := hx a ha
    exact ⟨-m,by rw [LinearMap.neg_apply,hm,Int.cast_neg]⟩

/-- No integrality condition is imposed on the central directions. -/
def fullWeights : R.Lattice where
  Q := R.allIntegral
  roots := R.lattice_integer
  integral := Set.Subset.rfl
  stable w β h := by
    intro a ha
    obtain ⟨⟨b,s⟩,hb⟩ := R.weyl_coroot w ⟨a,ha⟩
    obtain ⟨m,hm⟩ := h b.val b.prop
    have ht : w.val β (R.coroot a) = (if s then -β (R.coroot b.val)
      else β (R.coroot b.val)) := hb β
    cases s
    · exact ⟨m,ht.trans hm⟩
    exact ⟨-m,by rw [ht]; simp [hm]⟩

end BMSZ.Counting.Continuation.AV.Flag.Roots
