import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A derivative under a compact integral and a translated cutoff -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Filter Topology MeasureTheory

theorem group_shift_continuous {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (s u : G → ℝ) (h : ℝ → G) (hs : Continuous s) (hu : Continuous u) (hh : Continuous h) :
    Continuous (Function.uncurry fun t : ℝ ↦ fun g : G ↦ s g ^ 2 * u (h t * g)) := by
  show Continuous (fun p : ℝ × G => s p.2 ^ 2 * u (h p.1 * p.2))
  exact ((hs.comp continuous_snd).pow 2).mul
    (hu.comp ((hh.comp continuous_fst).mul continuous_snd))

end BMSZ.Theory.Paper.JAMS.Minimal
