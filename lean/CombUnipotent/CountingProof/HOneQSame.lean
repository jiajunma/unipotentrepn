import CombUnipotent.CountingProof.HeckeCellCharacter
import CombUnipotent.CountingProof.HOneQDouble
import CombUnipotent.CountingProof.HOneQForward
import CombUnipotent.CountingProof.HOneQBackward

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The canonical and signed double cells have the same indices. -/
theorem transpose_double_iff [Fintype W] {b : W} (hb : cs.IsLongest b) (o i : W) : i ∈ Wall.double (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W)) (simpleBasis cs hb) o ↔ i ∈ Wall.double (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W)) (columnBasis cs) o := by
  rw [← component_eq_double (simpleBasis cs hb) o i,
    ← component_eq_double (columnBasis cs) o i]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨transpose_path cs hb i o h₂, transpose_path cs hb o i h₁⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨transpose_path_back cs hb i o h₂, transpose_path_back cs hb o i h₁⟩

end BMSZ.Counting.Hecke
