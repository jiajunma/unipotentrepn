import CombUnipotent.Theory.WavefrontFourierRates

/-! # Local character limits with the actual Fourier measures -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical SchwartzMap ContDiff NNReal ENNReal

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel

variable (R : ScopedCharacter)


/-- The geometric part involves only the real flag, measures and
orbit charts. The Fourier multiplier is determined by the trace form. -/
structure MatchedData where
  a : ℕ
  η : Measure (realBlocks R.J.hp)
  ν : Measure (realRadical R.J.C R.J.P)
  [levi : η.IsAddHaarMeasure]
  [radical : ν.IsAddHaarMeasure]
  A : Tests R.J.C R.p.source
  B : Tests R.J.C R.p.target
  M : Orbital R.J.hp.adapted.space R.J.xs
  N : Orbital R.J.C (induceComplex R.J.s (finrank ℂ R.J.P) R.J.xs)
  chart : LocalCharts R.J.hp (verticalMeasure (compactHaar R.J.C) ν) M N
  coords : Coordinates R.J.hp (verticalMeasure (compactHaar R.J.C) ν) R.p A B

attribute [local instance] MatchedData.levi MatchedData.radical

namespace MatchedData
variable {R}
def Limits (D : MatchedData R) : Prop :=
  ∀ e, R.J.restriction e ∈ R.J.source.bounded →
    Asymptotic D.A (R.π e) D.a (ambientHaar D.η) (middlePoint R.J.hp)
      D.M (R.J.source.wf (R.J.restriction e)) ∧
    Asymptotic D.B (R.ρ e) (D.a + radicalDimension R.J.C R.J.P)
      (ambientHaar (normalizedHaar R.J.hp D.η D.ν (radical_frequency R.J.C R.J.P).choose))
      _root_.id D.N (R.J.target.wf (R.J.normalized e))

theorem expansions {D : MatchedData R} (h : D.Limits) : R.Expansions := by
  exact R.expansions_of_normalized D.a D.η D.ν (radical_frequency R.J.C R.J.P).choose
    (radical_frequency R.J.C R.J.P).choose_spec D.M D.N D.chart D.coords
    (fun e he ↦ (h e he).1) (fun e he ↦ (h e he).2)

end MatchedData

def ScopedCharacter.Matched : Prop := ∃ D : MatchedData R, D.Limits

theorem ScopedCharacter.of_matched (h : R.Matched) : R.Expansions := by
  obtain ⟨D,e⟩ := h
  exact MatchedData.expansions e

end BMSZ.Theory.WavefrontRow.Incidence.Germs
