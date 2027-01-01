import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVMem
import CombUnipotent.CountingProof.HOneVDown
import CombUnipotent.CountingProof.HOneVUp

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- All constant terms to be removed in a simple ascent. -/
theorem shifted_nonpositive (i : B) {x : W} {f : Regular W} (hf : IsColumn cs x f)
    (hx : cs.length x < cs.length (cs.simple i * x))
    (z : W) (hz : z ≠ cs.simple i * x) (n : ℤ) (hn : n ≤ 0) :
    (shifted cs i f z).coeff n =
      if z ∈ descentSet cs i x then (if n = 0 then (f z).coeff 1 else 0) else 0 := by
  by_cases hd : cs.length (cs.simple i * z) < cs.length z
  · rw [shifted_lower_coeff cs i hf hx z hz hd n hn]
    by_cases hzx : BruhatLE cs z x
    · have hzmem : z ∈ descentSet cs i x :=
        (mem_descentSet cs i x z).2 ⟨hzx, hd⟩
      simp only [if_pos hzmem]
    · have hfz : f z = 0 := hf.2.2.1 z hzx
      have hzmem : z ∉ descentSet cs i x := by
        intro hmem
        exact hzx ((mem_descentSet cs i x z).1 hmem).1
      simp only [hfz, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, if_neg hzmem, ite_self]
  · have hzmem : z ∉ descentSet cs i x := by
      intro hmem
      exact hd ((mem_descentSet cs i x z).1 hmem).2
    have hzero : (shifted cs i f z).coeff n = 0 :=
      (shifted_upper_coeff cs i hf z hz hd) n hn
    rw [hzero, if_neg hzmem]

end BMSZ.Counting.Hecke
