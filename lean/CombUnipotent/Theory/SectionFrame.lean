import CombUnipotent.Theory.SectionMultiplier
import CombUnipotent.Theory.GeneralLinearUnitaryCharacter

/-! # The normalized lifting vector over an outer parabolic -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.QuotientDual Analysis.OpenCell Filter Topology
open InducedUnitary MeasureTheory
open Analysis.OpenCell.Compact.Extension (order)

namespace SmoothInduction
variable {G H M L : Type} [Group G] [Group H] [Group M] [Group L]
    [TopologicalSpace G] {Z : Set (ℝ → G)}
    {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
    {A : Decomposition Q dk} {X : Action M}
    {χ : M →* ℂ} {t : Q →* M} {v : X.V}

open GLUnitary (twist line)
namespace Outer

/-- Dividing the inducing representation by the quotient character
cancels both the modulus and any common genuine twist. -/
def translate (X : Action M) (χ : M →* ℂ) (t : Q →* M) (q : Q) (v : X.V) : X.V :=
  (χ (t q))⁻¹ • X.act (t q) v

omit [TopologicalSpace G] in
theorem translate_mul (X : Action M) (χ : M →* ℂ) (t : Q →* M)
    (q r : Q) (v : X.V) :
    translate X χ t (q*r) v = translate X χ t q (translate X χ t r v) := by
  simp only [translate,map_mul,mul_apply_eq_comp,map_smul,mul_inv, mul_smul]

def Spherical (X : Action M) (χ : M →* ℂ) (t : Q →* M) (K : Subgroup G) (v : X.V) : Prop :=
  ∀ q : Q, q.val ∈ K → X.act (t q) v = χ (t q) • v

omit [TopologicalSpace G] [MeasurableSpace K] in
theorem Spherical.fixed (h : Spherical X χ t K v) (q : Q) (hq : q.val ∈ K) :
    translate X χ t q v = v := by
  rw [translate,h q hq,← mul_smul,inv_mul_cancel₀ (show χ (t q) ≠ 0 from (χ.toHomUnits _).ne_zero),one_smul]

/-- The definition is independent of the choice of the factorization in QK. -/
def frame (A : Decomposition Q dk) (X : Action M) (χ : M →* ℂ) (t : Q →* M)
    (v : X.V) (g : G) : X.V :=
  translate X χ t (A.q g) v

theorem Spherical.covariant (h : Spherical X χ t K v) (A : Decomposition Q dk)
    (q : Q) (g : G) :
    frame A X χ t v (q*g) = translate X χ t q (frame A X χ t v g) := by
  let r := q * A.q g
  let a := A.q (q*g)
  have he : (r : G) * A.κ g = (a : G) * A.κ (q*g) := by
    rw [show r = q * A.q g from rfl,Subgroup.coe_mul,mul_assoc,A.factor]
    exact (A.factor _).symm
  have hk : (↑(a⁻¹*r) : G) ∈ K := by
    have e : (↑(a⁻¹*r) : G) = (A.κ (q*g) : G) * (A.κ g : G)⁻¹ := by
      rw [Subgroup.coe_mul,Subgroup.coe_inv,inv_mul_eq_iff_eq_mul,← mul_assoc,
        eq_mul_inv_iff_mul_eq]
      exact he
    rw [e]
    exact K.mul_mem (A.κ _).property (K.inv_mem (A.κ _).property)
  have e := congrArg (translate X χ t a) (h.fixed _ hk)
  rw [← translate_mul,mul_inv_cancel_left] at e
  rw [frame,frame,← translate_mul]
  exact e.symm

end Outer
end SmoothInduction

end BMSZ.Theory
