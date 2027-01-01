import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HOneUCharacter
import CombUnipotent.CountingProof.HOneUAll
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- Every nonzero image vector generates the whole image under the two actions. -/
theorem regularProjection_generates [Fintype W] [FiniteDimensional ℂ V] (X : Representation ℂ W V) [X.IsIrreducible] (U : Submodule ℂ (W → ℂ)) (hU : BiStable U) (u : W → ℂ) (hu : regularProjection X u ∈ U) (hne : regularProjection X u ≠ 0) (v : W → ℂ) : regularProjection X v ∈ U := by
  obtain ⟨a, ha⟩ : ∃ a : W, regularProjection X u a ≠ 0 := by
    by_contra h
    push_neg at h
    apply hne
    funext a
    exact h a
  exact regularProjection_of_character X U hU
    (regularProjection_character_mem X U hU u hu a ha) v

end BMSZ.Counting.Hecke
