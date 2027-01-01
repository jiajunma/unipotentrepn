import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVMem

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- An ascent makes each correction index strictly shorter. -/
theorem descentSet_lt (cs : CoxeterSystem M W) (i : B) {x z : W} (hx : cs.length x < cs.length (cs.simple i * x)) (hz : z ∈ descentSet cs i x) : cs.length z < cs.length x := by
  obtain ⟨hbruhat, hleft⟩ := (mem_descentSet cs i x z).mp hz
  have hne : z ≠ x := by
    intro hzx
    subst z
    exact (not_lt_of_ge (le_of_lt hx)) hleft
  exact length_lt_of_bruhat_ne cs hbruhat hne

end BMSZ.Counting.Hecke
