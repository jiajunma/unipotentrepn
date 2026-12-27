import CombUnipotent.Analysis.OpenCellCompactCharacterQuaternionCenter

/-! # The simultaneous commutant of i and J on a complex plane -/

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

def complexI : (U →L[ℝ] U) :=
  LinearMap.toContinuousLinearMap (e.conj ((Complex.I • (LinearMap.id : V →ₗ[ℂ] V)).restrictScalars ℝ))

theorem complexI_apply (x : V) : complexI e (e x) = e (Complex.I • x) := by
  change e (Complex.I • e.symm (e x)) = _
  rw [e.symm_apply_apply]

variable (J : V →ₗ⋆[ℂ] V)

def conjugationJ : (U →L[ℝ] U) :=
  let f : V →ₗ[ℝ] V :=
    { toFun := J
      map_add' := map_add J
      map_smul' := fun t x ↦ by
        change J (t • x) = t • J x
        rw [← Complex.coe_smul,map_smulₛₗ,Complex.conj_ofReal,Complex.coe_smul] }
  LinearMap.toContinuousLinearMap (e.conj f)

theorem conjugationJ_apply (x : V) : conjugationJ e J (e x) = e (J x) := by
  change e (J (e.symm (e x))) = _
  rw [e.symm_apply_apply]

def complexPlane {s : ℝ} (hs : s = 1 ∨ s = -1) (hh : ∀ x, J (J x) = s • x) :
    Conjugation U where
  i := complexI e
  j := conjugationJ e J
  sign := s
  cases := hs
  ii x := by
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [complexI_apply,complexI_apply,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]
  jj x := by
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [conjugationJ_apply,conjugationJ_apply,hh,map_smul]
  ji x := by
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [complexI_apply,conjugationJ_apply,conjugationJ_apply,complexI_apply,map_smulₛₗ,
      Complex.conj_I,neg_smul,map_neg]

theorem central_complex (D : Datum I U) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hh : ∀ x, J (J x) = s • x)
    (h : ∀ X, X ∈ D.levi ↔ X*complexI e = complexI e*X ∧
      X*conjugationJ e J = conjugationJ e J*X) : D.Central :=
  D.central_conjugation (complexPlane e J hs hh) h

end Siegel
end Compact
end BMSZ.Analysis.OpenCell
