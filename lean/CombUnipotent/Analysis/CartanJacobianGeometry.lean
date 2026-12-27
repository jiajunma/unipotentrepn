import CombUnipotent.Analysis.CartanJacobianInverse

/-!
# Cartan integration from first-order matrix data

No input refers to the derivative of an inverse coordinate, a determinant
of a translated chart, or an integral in group or angular coordinates.
-/

noncomputable section
namespace BMSZ.Analysis.Polar

open Matrix Set RootDensity MeasureTheory

variable {G X B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    [Measure.IsAddHaarMeasure (volume : Measure X)]
    [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]

/-- A regular topological parametrization. The angular derivative may
fail to be nonsingular at the boundary of the chosen angular boxes. -/
structure Geometry (R : Signature) (t : G → Coord R.rank) (X B : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X]
    [NormedRing B] [NormedAlgebra ℝ B] where
  S : Section G (X × Coord R.rank)
  m : ℕ
  F : Factors R m S.D S.F B
  singular : DifferentiableOn ℝ (F.ρ ∘ S.Z) S.N
  region : Set (Coord R.rank)
  angles : Set X
  subset : region ⊆ R.chamber
  meas : MeasurableSet region
  angleMeas : MeasurableSet angles
  compact : IsCompact (closure angles)
  angular : Continuous F.A
  nonsingular : ∀ x ∈ angles, (F.A x).det ≠ 0
  domain : S.D = angles ×ˢ (region \ walls R)
  nonempty : S.D.Nonempty
  seams : ∃ N : Set X, volume N = 0 ∧ S.N ⊆ N ×ˢ univ ∪ univ ×ˢ walls R
  coord : ∀ x ∈ S.D, t (S.F x) = x.2

namespace Geometry

variable {R : Signature} {t : G → Coord R.rank} (Q : Geometry R t X B)

def chart : Chart G (X × Coord R.rank) :=
  Q.S.chart Q.F.ρ Q.F.smooth (fun x hx ↦ Q.F.immersion x hx
    (Q.nonsingular _ ((Q.domain ▸ hx : x ∈ Q.angles ×ˢ (Q.region \ walls R)).1))
    ((Q.domain ▸ hx : x ∈ Q.angles ×ˢ (Q.region \ walls R)).2.2)) Q.singular

omit [IsTopologicalGroup G] [BorelSpace G] [FiniteDimensional ℝ B] [FiniteDimensional ℝ X] in
theorem large : 0 < volume Q.angles ∧ 0 < volume Q.region := by
  have : Measure.IsAddHaarMeasure (volume : Measure (X × Coord R.rank)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have h := Q.S.src.measure_pos volume Q.nonempty
  rw [Q.domain,Measure.volume_eq_prod,Measure.prod_prod,measure_congr (off_walls R Q.region)] at h
  exact ⟨pos_of_ne_zero (left_ne_zero_of_mul h.ne'),pos_of_ne_zero (right_ne_zero_of_mul h.ne')⟩

def kak : KAK R t X where
  m := Q.m
  P := Q.chart
  H := Factors.differential (P := Q.chart) Q.F (fun g _ hx ↦ Q.S.unique g _ hx)
  angles := Q.angles
  region := Q.region
  subset := Q.subset
  meas := Q.meas
  large := Q.large.2
  angleMeas := Q.angleMeas
  angleLarge := Q.large.1
  domain := Q.domain
  wall := Q.seams
  regular := Q.nonsingular
  measurable := Q.angular.matrix_det.measurable
  finite := (Q.angular.matrix_det.continuousOn.integrableOn_compact Q.compact).mono_set
    subset_closure
  coord := Q.coord

def formula [MeasurableEq G] [MeasurableMul₂ G] (dg : Measure G) [SigmaFinite dg] [dg.IsMulLeftInvariant]
    [NeZero dg] (hc : (Q.S.F '' Q.S.D)ᶜ ⊆ Q.S.Z '' Q.S.N) (ht : Measurable t) : Symplectic.Formula R t dg :=
  Q.kak.formula dg hc ht

end Geometry
end BMSZ.Analysis.Polar
