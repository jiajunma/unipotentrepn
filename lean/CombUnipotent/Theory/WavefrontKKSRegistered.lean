import CombUnipotent.Theory.WavefrontKKSOrbital
import CombUnipotent.Theory.WavefrontChartRegistered

/-! # The same canonical orbital normalization on both sides of induction -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel

variable (R : ScopedCharacter)

variable (hk : 0 < finrank ℂ R.J.P)
    (hd : finrank ℂ (middle R.J.C R.J.P) = R.J.xs.sum)
    (hb : second R.J.xs ≤ finrank ℂ R.J.P)
    (c : ℝ≥0) [NeZero c]
    (hK : CompactCoordinates R.J.C R.J.P c)
    (hM : ∀ z : RealClasses R.J.hp.adapted.space R.J.xs,
      IsFiniteMeasureOnCompacts (kirillovMeasure z))
    (hN : ∀ z : RealClasses R.J.C (induceComplex R.J.s (finrank ℂ R.J.P) R.J.xs),
      IsFiniteMeasureOnCompacts (kirillovMeasure z))

include hk hd hb hK

theorem ScopedCharacter.localDensity_of_kirillov :
    LocalDensity R.J.hp (R.verticalMeasureOf c)
      (kirillovOrbital _ _ hM) (kirillovOrbital _ _ hN) :=
  R.localDensity_of_coordinates hk hd hb c (kirillovOrbital _ _ hM)
    (kirillovOrbital _ _ hN) hK (kirillov_coordinates _ _ hM) kirillov_law

variable (a : ℕ) (η : Measure (realBlocks R.J.hp)) [η.IsAddHaarMeasure]
    {A : Tests R.J.C R.p.source} {B : Tests R.J.C R.p.target}
    (D : Coordinates R.J.hp (R.verticalMeasureOf c) R.p A B)

include D

theorem ScopedCharacter.matched_of_kirillov
    (hs : ∀ e, R.J.restriction e ∈ R.J.source.bounded →
      Asymptotic A (R.π e) a (ambientHaar η) (middlePoint R.J.hp)
        (kirillovOrbital _ _ hM) (R.J.source.wf (R.J.restriction e)))
    (ht : ∀ e, R.J.restriction e ∈ R.J.source.bounded →
      Asymptotic B (R.ρ e) (a + radicalDimension R.J.C R.J.P)
        (ambientHaar (normalizedHaar R.J.hp η (R.radicalMeasure c)
          (radical_frequency R.J.C R.J.P).choose)) id (kirillovOrbital _ _ hN)
        (R.J.target.wf (R.J.normalized e))) :
    R.Matched :=
  R.matched_of_coordinates hk hd hb c (kirillovOrbital _ _ hM)
    (kirillovOrbital _ _ hN) hK (kirillov_coordinates _ _ hM) kirillov_law
    a η D hs ht

end BMSZ.Theory.WavefrontRow.Incidence.Germs
