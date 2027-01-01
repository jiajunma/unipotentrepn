import CombUnipotent.CountingProof.HeckeCellBasis
import CombUnipotent.CountingProof.HOneDTranslate

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Two translations of any set of indices. -/
theorem longest_image_involutive {b : W} (hb : cs.IsLongest b) : Function.Involutive (fun s : Set W => (fun x => b * x) '' s) := by
  intro s
  change (fun x : W => b * x) '' ((fun x : W => b * x) '' s) = s
  rw [Set.image_image]
  have h : (fun x : W => b * (b * x)) = (id : W → W) := by
    funext x
    exact longest_twice cs hb x
  rw [h, Set.image_id]

end BMSZ.Counting.Hecke
