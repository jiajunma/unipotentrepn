import CombUnipotent.Theory.JAMSClassicalCharacter

/-! # Properness, action on the cyclic vector and the central character orbit -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open Module BMSZ.Counting.Continuation.AV
open scoped Classical
open BMSZ BMSZ.Theory

theorem neutral_relations_proper (f : Family) (n : ℕ) (l : List ℤ) :
    (matrixRoots f n).relations (neutralFunctional f n l) ≠ ⊤ := by
  exact (matrixRoots f n).proper (neutralFunctional f n l)

theorem neutral_character_on (f : Family) (n : ℕ) (l : List ℤ) :
    onGenerator ((matrixRoots f n).relations (neutralFunctional f n l)) (classicalChar f n l) := by
  exact (matrixRoots f n).centre_theorem.system.on_verma (neutralFunctional f n l)

theorem neutral_character_orbit (f : Family) (n : ℕ) (l k : List ℤ) :
    classicalChar f n l = classicalChar f n k ↔ ∃ w : (matrixRoots f n).weyl, w.val
      (neutralFunctional f n l) = neutralFunctional f n k := by
  exact (matrixRoots f n).centre_orbits (matrixRoots f n).centre_theorem.system (neutralFunctional f n l) (neutralFunctional f n k)

end BMSZ.Theory.Paper.JAMS.Family
