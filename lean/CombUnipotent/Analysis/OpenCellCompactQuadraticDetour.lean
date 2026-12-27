import CombUnipotent.Analysis.OpenCellCompactQuadraticSpectrum

/-! # Real products of conjugate pencils -/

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
namespace Datum
variable (D : Datum I U)
open scoped ComplexConjugate
variable {D} {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Paper
variable (E : D.Paper V)

theorem block_apply (A : D.levi) (v : V) :
    E.complexBlock A v = E.e.symm (A.val (E.e v)) := rfl

theorem unit_block (A : D.levi) :
    IsUnit (E.complexBlock A) ↔ IsUnit A.val := by
  rw [ContinuousLinearMap.isUnit_iff_bijective,Module.End.isUnit_iff]
  constructor
  · intro h
    have h₁ := E.e.bijective.comp (h.comp E.e.symm.bijective)
    have hh : E.e ∘ E.complexBlock A ∘ E.e.symm = A.val := by
      ext x
      simp [block_apply]
    rwa [hh] at h₁
  · intro h
    exact E.e.symm.bijective.comp (h.comp E.e.bijective)

theorem block_diff (A : D.levi) :
    E.complexBlock (D.eye-A) = 1-E.complexBlock A := by
  apply LinearMap.ext
  intro v
  change E.e.symm (E.e v - A.val (E.e v)) = v - E.e.symm (A.val (E.e v))
  rw [map_sub,E.e.symm_apply_apply]

theorem block_detour (X : D.levi) (z : ℂ) :
    E.complexBlock (detour X z) =
      (1-z • E.complexBlock X)*(1-conj z • E.complexBlock X) := by
  let F : Module.End ℂ V := E.complexBlock X
  have ht : (1-z • F)*(1-conj z • F) =
      1 - (2*z.re) • F + (Complex.normSq z) • (F*F) := by
    rw [sub_mul,one_mul,mul_sub,mul_one,smul_mul_assoc,mul_smul_comm,smul_smul,
      Complex.mul_conj,Complex.coe_smul,← Complex.coe_smul (2*z.re),← Complex.add_conj,
      add_smul]
    abel
  rw [ht]
  apply LinearMap.ext
  intro v
  change E.e.symm (E.e v - (2*z.re) • X.val (E.e v) +
    Complex.normSq z • X.val (X.val (E.e v))) =
      v - (2*z.re) • (E.complexBlock X v) +
        Complex.normSq z • E.complexBlock X (E.complexBlock X v)
  simp only [block_apply,map_add,map_sub,map_smul,E.e.symm_apply_apply,E.e.apply_symm_apply]

theorem unit_detour (X : D.levi) (z : regular (E.complexBlock X)) :
    IsUnit (detour X z.val).val := by
  rw [← E.unit_block,E.block_detour]
  exact z.prop.1.mul z.prop.2

end Paper
end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
