import CombUnipotent.Theory.InducedUnitaryFactorization

/-! # The compact integral for the common Iwasawa decomposition -/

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

variable [IsTopologicalGroup G] [BorelSpace K] [dk.IsMulRightInvariant]

theorem jacobian (g : G) (f : K → ℝ) (hf : Measurable f) :
    (∫ k : K, (δ (q R (k.val*g)).val : ℝ) * f (κ R (k.val*g)) ∂dk) = ∫ k, f k ∂dk := by
  let b := transport R (base K g)
  simp_rw [weight R,formula R]
  exact (integral_mul_right_eq_self (fun k ↦ b.jac k * f (b.move k)) (part K g)
    (μ := dk)).trans (integral b f hf)

/-- Normalized induction, with no compact Jacobian as an input. -/
def decompose : Decomposition P dk where
  δ := {
    toFun a := (δ a.val : ℝ)
    map_one' := by simpa using congrArg NNReal.toReal (R.one 1)
    map_mul' := fun a b ↦ by rw [Subgroup.coe_mul,R.covariant _ a.prop,NNReal.coe_mul] }
  positive a := NNReal.coe_pos.mpr (R.positive a.val)
  q := q R
  κ := κ R
  factor := split R
  jac g f hf := jacobian R g f hf.measurable

theorem modulus (a : P) : (decompose R).δ a = δ a.val := rfl

end Transversal

end BMSZ.Theory.InducedUnitary
