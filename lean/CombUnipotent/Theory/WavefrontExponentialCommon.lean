import CombUnipotent.Theory.WavefrontExponentialLocal

/-! # Recover the full constant-term identity from pointwise exponential data -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {c : ℝ≥0}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

namespace ExponentialFibre

attribute [local instance] CharacterSpace.Parabolic.measK CharacterSpace.Parabolic.measN

variable {L G : Type} [Group L] [Group G] {p : CharacterSpace.Parabolic L G}
    {A : Tests C p.source} {B : Tests C p.target}
    {κ : p.K → C.compactGroup} {dR : Measure (realRadical C P)}
    {ψ : Chart V → ℂ} {l : L}

namespace LocalCharts

variable {hp : Isotropic C P} [dR.IsAddHaarMeasure] (q : LocalCharts hp p A B dR)

theorem jacobian (F : Chart V → ℂ) (hF : Continuous F) (l : L) :
    (Real.sqrt (p.modulus l) : ℂ) *
      (∫ k, ∫ n, B.amp (element p l k n) * F (B.log (element p l k n)) ∂p.dn ∂p.dk) =
      q.multiplier l * ∫ v, q.ψ (act (A.log l) v) *
        F (act (A.log l) v) ∂verticalMeasure (compactHaar C) dR := by
  by_cases h : l ∈ q.active
  · rw [multiplier, dite_eq_left h]
    exact (q.fibre l h).jacobian F q.smooth q.support hF q.compact
  rw [multiplier, dite_eq_right h]
  simp only [element, (q.outside l h).2, zero_mul, integral_zero, mul_zero]

def common : CommonChart hp (verticalMeasure (compactHaar C) dR) p A B where
  matrix := q.matrix
  diagonal := q.diagonal
  J := q.multiplier
  c := q.ψ
  source := q.source_eq
  bounded := q.bounded
  continuous := q.smooth
  small := q.small
  unit := q.unit
  jacobian := q.jacobian

def coordinates : Coordinates hp (verticalMeasure (compactHaar C) dR) p A B :=
  q.common.coordinates

end LocalCharts

end ExponentialFibre

end BMSZ.Theory.WavefrontRow.Incidence.Germs
