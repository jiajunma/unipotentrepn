import CombUnipotent.Homogeneous.DoubleRankEvaluation

/-! # The first rank formula on each central sector -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct
open Stabilizer SYD AC.Bundles

variable {V W U G H K : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  [Group G] [Group H] [Group K]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {R : ClassicalSpace U}
  {s : Cover G C} {t : Cover H P} {r : Cover K R}
  {xs ys zs : DualPart} {b : Analysis.Kind}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- The full first geometric lift, tested as in the corresponding
row of Proposition 10.5, on the matching and opposite sectors. -/
theorem first_rank_at (s : Cover G C) (t : Cover H P)
    (b : Analysis.Kind) (xs : DualPart) (hs : AC.ClassicalCover s)
    (ht : AC.ClassicalCover t) : FirstRankFormula s t b xs hs ht := by
  intro hd _ hG D hD
  let ys := DualPart.momentDescent xs (finrank ℂ V)
  obtain ⟨L,hL,rfl⟩ := integral_model hs ht (regular_transfer hd hG.1 hs ht) hD
  let d := transferComplex hs ht L
  constructor
  · intro x hx j
    refine LinearMap.eqOn_span (f := (orbitRank (dualCover t) j).comp
      (d.comp (testedSource b hs ys))) (g :=
      incidentFactor b xs (finrank ℂ V) • sourceRankAt s ys j) ?_ hx
    rintro _ ⟨A,hg,rfl⟩
    exact entry_tested hs ht hL hd hG hg j
  intro x hx
  constructor
  · refine LinearMap.eqOn_span (f := d) (g := 0) ?_ hx
    rintro _ ⟨A,ha,rfl⟩
    exact entry_opposite hs ht hL ha
  refine LinearMap.eqOn_span (f := d.comp (determinantClass hs ys)) (g := 0) ?_ hx
  rintro _ ⟨A,ha,rfl⟩
  rw [LinearMap.comp_apply,determinantClass_entry]
  exact entry_opposite hs ht hL (determinant_opposite ha)

end BMSZ.Homogeneous
