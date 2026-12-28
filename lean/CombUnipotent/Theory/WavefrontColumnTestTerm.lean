import CombUnipotent.Theory.WavefrontColumnTestRadical

/-! # The normalized constant term preserves the compact smooth test space -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

variable (dn : Measure u.frame.native.par.N) [dn.IsHaarMeasure]

theorem test_term {f : U.G → ℂ} (hf : f ∈ testFunctions U.G) :
    term u dn f ∈ testFunctions (Levi u) := by
  obtain ⟨L,S,hL,hS,hw⟩ := support_window u hf.1.isCompact
  constructor
  · refine HasCompactSupport.intro hL fun l hl ↦ ?_
    have h (k) (n) : integrand u f l k n = 0 := by
      by_contra hn
      exact hl (hw k l n (subset_tsupport f hn)).1
    simp [term,h]
  apply (half_modulus_jets u).mul
  apply radical_jets u dn hf.2 hS
  intro l k n h
  by_contra hn
  exact h (hw k l n (subset_tsupport f hn)).2

def canonicalTests (source : ClassicalTests (Levi u)) (target : ClassicalTests U.G) :
    TraceTests u where
  source := source.space
  target := target.space
  dn := dn
  cont f := Jets.continuous f.prop.2
  compact f := f.prop.1
  member f := test_term u dn f.prop

def radicalHaar : Measure u.frame.native.par.N :=
  let : LocallyCompactSpace u.frame.native.par.N := (radical_closed u).locallyCompactSpace
  Measure.haar

instance : (radicalHaar u).IsHaarMeasure := by
  let : LocallyCompactSpace u.frame.native.par.N := (radical_closed u).locallyCompactSpace
  unfold radicalHaar
  infer_instance

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
