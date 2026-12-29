import CombUnipotent.Annihilator.FiniteDominant

/-! # Distinct orbit sums are virtual finite characters
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Tensors
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} (T : Tensors Q)

theorem orbit_characters :
  OrbitCharacters T := by
  exact T.orbitCharacters_of_dominantModules R.root_geometry R.dominant_modules

end BMSZ.Counting.Continuation.AV.Tensors
