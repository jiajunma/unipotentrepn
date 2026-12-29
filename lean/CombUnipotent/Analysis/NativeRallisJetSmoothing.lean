import CombUnipotent.Analysis.NativeRallisJetNorm

/-! # Smoothing on the target from the continuous orbit estimates -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace InducedEstimate
variable {G B E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E] [T2Space E]
  {π : G →* (E →L[ℂ] E)} {n : ℕ} {D : Fin n → E →L[ℂ] E}

def target_smoothing (c : Coordinates G B n)
    (hs : ∀ x, Continuous fun g ↦ π g x) (hd : ∀ j, Generates π (c.d j) (D j)) :
    Smoothing π D where
  A h := (Window.unit c).smear hs h (profile n 1 one_pos).f
  close q := by
    have := BMSZ.Analysis.SectionTen.Moment.separating (X := E)
    obtain ⟨p, hp⟩ := derivative_seminorm c hs hd q
    obtain ⟨C, hC, he⟩ := first_error c hs hd q
    refine ⟨p,C,hC,?_⟩
    filter_upwards [he 1 one_pos] with h hh x
    simpa only [mul_one] using hh (profile n 1 one_pos) x (p.p x) (apply_nonneg _ _) (hp x)
  bounded q := (Window.unit c).uniform_bound hs hd q (profile n 1 one_pos).f

end InducedEstimate
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
