import CombUnipotent.LeviExtension.InducedGradeSplit
import CombUnipotent.LeviExtension.InducedLeviRecover
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- All three factors are unique as matrices in the chosen frame. -/
theorem levi_unique (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hs : s 1 = 1) (hS : ∀ a b, s (a * b) = s b * s a) (p : Matrix κ κ ℂ) (d : Matrix κ κ ℂ) (hd : leviDiagonal l C s d) (x u : Matrix κ κ ℂ) (hx : radicalSlice l 1 C s x) (hu : radicalSlice l 2 C s u) (hp : p = d * radicalMatrix x u) (e a b : Matrix κ κ ℂ) (he : leviDiagonal l C s e) (ha : radicalSlice l 1 C s a) (hb : radicalSlice l 2 C s b) (hq : p = e * radicalMatrix a b) : d = e ∧ x = a ∧ u = b := by
  have hdxu := levi_read_factors l C s hs hS p d hd x u hx hu hp
  have heab := levi_read_factors l C s hs hS p e he a b ha hb hq
  have hde : d = e := hdxu.1.symm.trans heab.1
  have hxu : x + u = a + b := hdxu.2.symm.trans heab.2
  obtain ⟨hxa, hub⟩ := radical_grade_unique l x u a b hx.1 hu.1 ha.1 hb.1 hxu
  exact ⟨hde, hxa, hub⟩

end BMSZ.Theory.LeviExtension
