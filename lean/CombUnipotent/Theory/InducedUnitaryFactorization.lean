import CombUnipotent.Theory.InducedUnitaryTransversal
import CombUnipotent.Analysis.OpenCellCompactOrbitModel

/-! # From the Jacobian for each translate to a common Iwasawa factorization -/

noncomputable section

namespace BMSZ.Theory.InducedUnitary
open MeasureTheory
open scoped Classical

open Analysis.Cutoff Analysis.OpenCell.Compact
open scoped NNReal ENNReal
open Filter

namespace Transversal
variable {G Ω : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
    {K P : Subgroup G} [MeasurableSpace K] {dk : Measure K}
    {p : G → Ω} {δ : G → ℝ≥0} (R : OrbitModel P p K.subtype δ dk)

omit [TopologicalSpace G] in
theorem integral (b : Change dk) (f : K → ℝ) (hf : Measurable f) :
    (∫ k, b.jac k * f (b.move k) ∂dk) = ∫ k, f k ∂dk := by
  let j := fun k ↦ ENNReal.ofReal (b.jac k)
  have ht : ∀ᵐ k ∂dk, j k < ∞ := Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have e := integral_map_of_stronglyMeasurable (μ := dk.withDensity j) b.meas
    hf.stronglyMeasurable
  rw [show Measure.map b.move (dk.withDensity j) = dk from b.push,
    integral_withDensity_eq_integral_toReal_smul b.measJac.ennreal_ofReal ht] at e
  refine Eq.trans ?_ e.symm
  apply integral_congr_ae
  exact Eventually.of_forall fun k ↦ by simp only [ENNReal.toReal_ofReal (b.pos k).le,smul_eq_mul]

def transport (g : G) : Change dk := (R.jacobian g).choose

/-- On each orbit of compact left translation use the same change of
variables. Pointwise choices of factorizations at different k are insufficient. -/
def κ (g : G) : K := (transport R (base K g)).move (part K g)

theorem formula (k : K) (g : G) :
    κ R (k.val*g) = (transport R (base K g)).move (k*part K g) := by
  rw [κ,invariant,translate]

theorem projection (g : G) : p (κ R g) = p g := by
  have e : p (κ R g) = p ((part K g).val * base K g) :=
    ((R.jacobian (base K g)).choose_spec (part K g)).1
  rwa [factor] at e

def q (g : G) : P :=
  ⟨g * (κ R g).val⁻¹,(R.quotient _ _).mp (projection R g).symm⟩

theorem split (g : G) : (q R g).val * (κ R g).val = g := inv_mul_cancel_right _ _

include R in
theorem density (g : G) : δ (q R g).val = δ g := by
  have e := R.covariant _ (q R g).prop (κ R g).val
  rw [split,show δ (κ R g).val = 1 from R.one _,mul_one] at e
  exact e.symm

theorem weight (k : K) (g : G) :
    (δ (q R (k.val*g)).val : ℝ) = (transport R (base K g)).jac (k*part K g) := by
  rw [density R]
  have e : (transport R (base K g)).jac (k*part K g) =
      (δ ((k*part K g).val * base K g) : ℝ) :=
    ((R.jacobian (base K g)).choose_spec (k*part K g)).2
  rw [e,Subgroup.coe_mul,mul_assoc,factor]

end Transversal

end BMSZ.Theory.InducedUnitary
