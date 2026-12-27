import CombUnipotent.Analysis.OpenCellCompactTenStep

/-! # Continuous elementary families in real coordinates on the induction plane -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped ComplexConjugate
namespace Siegel
namespace Quaternionic
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {D : Datum I U} (E : D.Paper V) (hJ : E.s = -1)
  (f : V →ₗ[ℂ] ℂ)

open ContinuousLinearMap
include hJ in
theorem neg (v : V) : E.J (E.J v) = -v := by rw [E.square,hJ,neg_one_smul]

def move (d : V) : D.levi := by
  refine ⟨Symplectic.asReal E.e (step E.J f d),(E.commutant _).mpr ⟨?_,?_⟩⟩
  · apply ContinuousLinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := E.e.surjective y
    rw [mul_def,mul_def,comp_apply,comp_apply,complexI_apply,
      Symplectic.asReal_apply,Symplectic.asReal_apply,complexI_apply,map_smul]
  · apply ContinuousLinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := E.e.surjective y
    rw [mul_def,mul_def,comp_apply,comp_apply,conjugationJ_apply,
      Symplectic.asReal_apply,Symplectic.asReal_apply,conjugationJ_apply,commute E.J (neg E hJ)]

theorem move_apply (d v : V) : E.complexBlock (move E hJ f d) v = step E.J f d v := by
  rw [E.block_apply]
  change E.e.symm (Symplectic.asReal E.e (step E.J f d) (E.e v)) = _
  rw [Symplectic.asReal_apply,E.e.symm_apply_apply]

def curve (d e : V) (z : ℂ) :=
  D.eye + z.re • (move E hJ f d - D.eye) + z.im • (move E hJ f e - D.eye)

theorem continuous (d e : V) : Continuous (curve E hJ f d e) := by
  unfold curve
  fun_prop

theorem curve_apply (d e : V) (z : ℂ) (v : V) :
    E.complexBlock (curve E hJ f d e z) v = step E.J f (z.re • d + z.im • e) v := by
  have h (d : V) : (move E hJ f d).val (E.e v) = E.e (step E.J f d v) :=
    Symplectic.asReal_apply _ _ _
  rw [E.block_apply]
  change E.e.symm (E.e v + z.re • ((move E hJ f d).val (E.e v) - E.e v)
    + z.im • ((move E hJ f e).val (E.e v) - E.e v)) = _
  simp only [h,map_add,map_sub,map_smul,E.e.symm_apply_apply,step,LinearMap.coe_mk,
    AddHom.coe_mk,add_sub_cancel_left]
  have h' (r : ℝ) (w : V) : E.J (r • w) = r • E.J w := by
    rw [← Complex.coe_smul,map_smulₛₗ,Complex.conj_ofReal,Complex.coe_smul]
  rw [h',h',smul_add,smul_add,smul_sub,smul_sub,smul_comm (z.re) (f v),
    smul_comm (z.im) (f v),smul_comm (z.re) (conj _),smul_comm (z.im) (conj _)]
  abel

end Quaternionic
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
