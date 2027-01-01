import CombUnipotent.CountingProof.HOneFLength
import CombUnipotent.CountingProof.HeckeDescents

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u u'
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')
variable {L L' : Type}

/-- The identification of simple systems matches the increasing sets. -/
theorem increasingSet_transport (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (x : W) (i : B) :
    f i ∈ increasingSet cs' (e x) ↔ i ∈ increasingSet cs x := by
  change cs'.length (e x) < cs'.length (e x * cs'.simple (f i)) ↔
    cs.length x < cs.length (x * cs.simple i)
  rw [← hs i, ← map_mul, transport_length cs cs' e f hs x,
    transport_length cs cs' e f hs (x * cs.simple i)]

end BMSZ.Counting.Hecke
