import CombUnipotent.Annihilator.FiniteRepresentatives
import CombUnipotent.Annihilator.TensorObject
import CombUnipotent.Annihilator.HighestLength

/-! # Tensor representatives and character algebra action for every lattice -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {n : ℕ} {M N : Fibre D.U}

theorem Tensors.products_law (T : Tensors Q) {I : Type} {Y : HighestLabels B I}
    (h : FiniteHighest Y) : ∃ P : Products T Y.obj, P.ModuleLaw := by
  obtain ⟨P⟩ := T.products h
  obtain ⟨Z⟩ := R.presentations_of_finite h
  exact ⟨P,Z.module_law P⟩

theorem tensor_existence (Q : R.Lattice) : TensorExistence Q :=
  ⟨finiteFactors Q,fun _ _ h ↦ (finiteFactors Q).products_law h⟩

theorem Flag.Roots.highest_category (R : B.Roots) (ho : CentreOrbits R) :
    BMSZ.LocalAssumptions.HighestCategory R where
  existence := R.highest_existence ho
  tensors := tensor_existence

end BMSZ.Counting.Continuation.AV
