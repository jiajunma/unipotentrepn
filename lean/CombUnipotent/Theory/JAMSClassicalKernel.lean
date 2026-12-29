import CombUnipotent.Theory.JAMSClassicalVerma
import CombUnipotent.Theory.JAMSClassicalCentralTest
import CombUnipotent.Theory.JAMSStableComparison

/-! # Nonzero cyclic module and the character on the whole invariant center -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open Module BMSZ.Counting.Continuation.AV
open scoped Classical
open BMSZ BMSZ.Theory

theorem classical_verma_proper {f : Family} {n : ℕ} (hc : classicalSize f n) {l : List ℤ} (hl :
    l.length = n / 2) :
    f.verma n l ≠ ⊤ := by
  rw [← classical_verma hc hl]
  exact neutral_relations_proper f n l

theorem classical_character_on {f : Family} {n : ℕ} (hc : classicalSize f n) {l : List ℤ} (hl :
    l.length = n / 2) :
    onGenerator (f.verma n l) (classicalChar f n l) := by
  rw [← classical_verma hc hl]
  exact neutral_character_on f n l

theorem classical_kernel_character {f : Family} {n : ℕ} (hc : classicalSize f n) {l : List ℤ} (hl :
    l.length = n / 2) :
    f.kernel n l = fixedKernel (classicalChar f n l) := by
  apply kernel_eq_fixedKernel (classicalChar f n l)
  · rw [← classical_verma hc hl]
    exact neutral_relations_proper f n l
  · rw [← classical_verma hc hl]
    exact neutral_character_on f n l

end BMSZ.Theory.Paper.JAMS.Family
