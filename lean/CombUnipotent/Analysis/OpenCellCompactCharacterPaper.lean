import CombUnipotent.Analysis.OpenCellCompactCharacterComplex

/-! # The extra operators and the determinant character in the paper -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
namespace Siegel
open ContinuousLinearMap
variable {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (e : V ≃ₗ[ℝ] U)

namespace Datum
variable (D : Datum I U)

/-- Complex coordinates on the real induction plane, with multiplication
by i and the real or quaternionic structure among the auxiliary operators.
Signs or real linear combinations of these symmetries do not change the
commutant. -/
structure Paper (V : Type*) [AddCommGroup V] [Module ℂ V] where
  e : V ≃ₗ[ℝ] U
  J : V →ₗ⋆[ℂ] V
  s : ℝ
  sign : s = 1 ∨ s = -1
  square : ∀ x, J (J x) = s • x
  imag : ∃ n, D.a n = complexI e
  conj : ∃ n, D.a n = conjugationJ e J
  span : ∀ n, ∃ a b c d : ℝ, D.a n = a • (1:(U →L[ℝ] U)) + b • complexI e +
      c • conjugationJ e J + d • (complexI e * conjugationJ e J)

namespace Paper
variable {D} (W : D.Paper V)

theorem commutant (X : (U →L[ℝ] U)) : X ∈ D.levi ↔
    X * complexI W.e = complexI W.e * X ∧
    X * conjugationJ W.e W.J = conjugationJ W.e W.J * X := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := W.imag
    obtain ⟨j,hj⟩ := W.conj
    rw [← hi,← hj]
    exact ⟨h i,h j⟩
  · rintro ⟨hi,hj⟩ n
    have he : X*(complexI W.e*conjugationJ W.e W.J) =
        complexI W.e*conjugationJ W.e W.J*X := by
      rw [← mul_assoc,hi,mul_assoc,hj,mul_assoc]
    obtain ⟨a,b,c,d,h⟩ := W.span n
    rw [h]
    simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,hi,hj,he]

include W in
theorem central : D.Central :=
  central_complex W.e W.J D W.sign W.square W.commutant

def complexBlock (A : D.levi) := complexLinear W.e A.val ((W.commutant _).mp A.prop).1

theorem det_power (A : D.levi) (ν : ℝ) :
    ‖(W.complexBlock A).det‖ ^ ν = |A.val.det| ^ (ν / 2) :=
  complex_det_pow W.e A.val _ ν

end Paper
end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
