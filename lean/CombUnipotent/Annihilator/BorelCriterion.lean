import CombUnipotent.Annihilator.DufloWitness

/-! # A finite Borel space inside every highest label
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall BMSZ.Theory
open scoped Classical

theorem HighestLabels.borel_in_label {D : LieData} {B : Flag D} {I : Type} (Y : HighestLabels B I) (i : I) :
  ∃ W : Submodule ℂ (Y.obj i).V, B.BorelStable (Y.obj i) W ∧ FiniteDimensional ℂ W ∧ W ≠ ⊥ := by
  letI : Nontrivial (Y.obj i).V := (Y.simple i).1
  obtain ⟨v, hv⟩ := exists_ne (0 : (Y.obj i).V)
  obtain ⟨W, hWfg, hvW, hWstable⟩ := (Y.belongs i).2 v
  refine ⟨W, hWstable, ?_, ?_⟩
  · exact Module.Finite.of_fg hWfg
  · intro hW
    apply hv
    simpa [hW] using hvW

end BMSZ.Counting.Continuation.AV
