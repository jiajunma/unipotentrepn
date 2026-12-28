import CombUnipotent.Theory.WavefrontFourierActual
import CombUnipotent.Theory.WavefrontVerticalExpansion

/-! # Single-group expansion data with the derived linear Fourier identity -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical SchwartzMap ContDiff NNReal ENNReal

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel

variable (R : ScopedCharacter)

/-- Two single-group limits in explicitly matched Haar measures suffice.
An ordinary local change of variables and local orbital charts are still required. -/
theorem ScopedCharacter.expansions_of_normalized (a : ℕ)
    (η : Measure (realBlocks R.J.hp)) [η.IsAddHaarMeasure]
    (ν : Measure (realRadical R.J.C R.J.P)) [ν.IsAddHaarMeasure]
    (U : realRadical R.J.C R.J.P ≃L[ℝ] realRadical R.J.C R.J.P)
    (hU : ∀ z y, 2 * Real.pi * inner ℝ z (U y) = radicalPhase R.J.C R.J.P z y)
    {A : Tests R.J.C R.p.source} {B : Tests R.J.C R.p.target}
    (M : Orbital R.J.hp.adapted.space R.J.xs)
    (N : Orbital R.J.C (induceComplex R.J.s (finrank ℂ R.J.P) R.J.xs))
    (W : LocalCharts R.J.hp (verticalMeasure (compactHaar R.J.C) ν) M N)
    (D : Coordinates R.J.hp (verticalMeasure (compactHaar R.J.C) ν) R.p A B)
    (hs : ∀ e, R.J.restriction e ∈ R.J.source.bounded →
      Asymptotic A (R.π e) a (ambientHaar η) (middlePoint R.J.hp)
        M (R.J.source.wf (R.J.restriction e)))
    (ht : ∀ e, R.J.restriction e ∈ R.J.source.bounded →
      Asymptotic B (R.ρ e) (a + radicalDimension R.J.C R.J.P)
        (ambientHaar (normalizedHaar R.J.hp η ν U)) id N (R.J.target.wf (R.J.normalized e))) :
    R.Expansions := by
  let F := Fourier.of_slice (normalizedHaar R.J.hp η ν U) η
    (normalized_slice R.J.hp (compactHaar R.J.C) η ν U hU)
  let q : Context R.J.hp R.J.s R.J.xs R.p :=
    { ν := verticalMeasure (compactHaar R.J.C) ν
      a := a
      b := radicalDimension R.J.C R.J.P
      haar := vertical_haar _ _
      fourier := F
      source := M
      target := N
      charts := W
      A := A
      B := B
      coords := D }
  exact ⟨q,fun e he ↦ ⟨hs e he,ht e he⟩⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
