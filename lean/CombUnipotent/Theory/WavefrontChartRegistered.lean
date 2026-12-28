import CombUnipotent.Theory.WavefrontChartDensity
import CombUnipotent.Theory.WavefrontBranchMatched

/-! # The registered orbit measures with the prescribed quotient normalization -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel

variable (R : ScopedCharacter)

abbrev ScopedCharacter.radicalMeasure (c : ℝ≥0) :=
  radicalHaar (radical_frequency R.J.C R.J.P).choose c

abbrev ScopedCharacter.verticalMeasureOf (c : ℝ≥0) :=
  verticalMeasure (compactHaar R.J.C) (R.radicalMeasure c)

variable (hk : 0 < finrank ℂ R.J.P)
    (hd : finrank ℂ (middle R.J.C R.J.P) = R.J.xs.sum)
    (hb : second R.J.xs ≤ finrank ℂ R.J.P)
    (c : ℝ≥0) [NeZero c]
    (M : Orbital R.J.hp.adapted.space R.J.xs)
    (N : Orbital R.J.C (induceComplex R.J.s (finrank ℂ R.J.P) R.J.xs))
    (hK : CompactCoordinates R.J.C R.J.P c)
    (hM : OrbitalCoordinates M)
    (hN : ∀ z, LiouvilleRule z (N.μ z))

include hk hd hb hK hM hN

theorem ScopedCharacter.localDensity_of_coordinates :
    LocalDensity R.J.hp (R.verticalMeasureOf c) M N :=
  Germs.localDensity_of_coordinates R.J.s (radical_frequency R.J.C R.J.P).choose
    (radical_frequency R.J.C R.J.P).choose_spec R.J.hs hk hd hb hM hN hK

variable (a : ℕ) (η : Measure (realBlocks R.J.hp)) [η.IsAddHaarMeasure]
    {A : Tests R.J.C R.p.source} {B : Tests R.J.C R.p.target}
    (D : Coordinates R.J.hp (R.verticalMeasureOf c) R.p A B)

include D

def MatchedData.of_coordinates : MatchedData R :=
  MatchedData.of_density R hk hd hb a η (R.radicalMeasure c) M N
    (R.localDensity_of_coordinates hk hd hb c M N hK hM hN) D

theorem ScopedCharacter.matched_of_coordinates
    (hs : ∀ e, R.J.restriction e ∈ R.J.source.bounded →
      Asymptotic A (R.π e) a (ambientHaar η) (middlePoint R.J.hp)
        M (R.J.source.wf (R.J.restriction e)))
    (ht : ∀ e, R.J.restriction e ∈ R.J.source.bounded →
      Asymptotic B (R.ρ e) (a + radicalDimension R.J.C R.J.P)
        (ambientHaar (normalizedHaar R.J.hp η (R.radicalMeasure c)
          (radical_frequency R.J.C R.J.P).choose)) id N (R.J.target.wf (R.J.normalized e))) :
    R.Matched :=
  ⟨MatchedData.of_coordinates R hk hd hb c M N hK hM hN a η D,fun e he ↦ ⟨hs e he,ht e he⟩⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
