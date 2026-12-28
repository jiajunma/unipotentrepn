import CombUnipotent.Theory.WavefrontBranchDensity
import CombUnipotent.Theory.WavefrontFourierMatched

/-! # Registered character limits with the local branch density -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel

variable (R : ScopedCharacter) (hk : 0 < finrank ℂ R.J.P)
    (hd : finrank ℂ (middle R.J.C R.J.P) = R.J.xs.sum)
    (hb : second R.J.xs ≤ finrank ℂ R.J.P)
    (a : ℕ) (η : Measure (realBlocks R.J.hp)) [η.IsAddHaarMeasure]
    (ν : Measure (realRadical R.J.C R.J.P)) [ν.IsAddHaarMeasure]
    {A : Tests R.J.C R.p.source} {B : Tests R.J.C R.p.target}
    (M : Orbital R.J.hp.adapted.space R.J.xs)
    (N : Orbital R.J.C (induceComplex R.J.s (finrank ℂ R.J.P) R.J.xs))
    (W : LocalDensity R.J.hp (verticalMeasure (compactHaar R.J.C) ν) M N)
    (D : Coordinates R.J.hp (verticalMeasure (compactHaar R.J.C) ν) R.p A B)

include hk hd hb W D

def MatchedData.of_density : MatchedData R where
  a := a
  η := η
  ν := ν
  A := A
  B := B
  M := M
  N := N
  chart := W.charts R.J.hs hk hd hb
  coords := D

theorem ScopedCharacter.matched_of_density
    (hs : ∀ e, R.J.restriction e ∈ R.J.source.bounded →
      Asymptotic A (R.π e) a (ambientHaar η) (middlePoint R.J.hp)
        M (R.J.source.wf (R.J.restriction e)))
    (ht : ∀ e, R.J.restriction e ∈ R.J.source.bounded →
      Asymptotic B (R.ρ e) (a + radicalDimension R.J.C R.J.P)
        (ambientHaar (normalizedHaar R.J.hp η ν (radical_frequency R.J.C R.J.P).choose))
        id N (R.J.target.wf (R.J.normalized e))) :
    R.Matched :=
  ⟨MatchedData.of_density R hk hd hb a η ν M N W D,fun e he ↦ ⟨hs e he,ht e he⟩⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
