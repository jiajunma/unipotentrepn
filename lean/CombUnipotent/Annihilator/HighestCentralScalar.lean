import CombUnipotent.Annihilator.VermaMonomials
import CombUnipotent.Annihilator.HighestLine
import CombUnipotent.Annihilator.ChamberDirection
import CombUnipotent.Annihilator.NegativeSpan
import CombUnipotent.Annihilator.Central

/-! # Central scalar on the highest line of the actual Verma quotient -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


theorem vector_ne (ν : B.Weight) : R.vector ν ≠ 0 := by
  intro hz
  apply R.proper ν
  rw [← R.presented_kernel]
  apply top_unique
  intro u _
  change (R.presented ν).d u (R.vector ν) = 0
  rw [hz,map_zero]

theorem central_line (ν : B.Weight) (z : Subalgebra.center ℂ D.U) :
    ∃ a : ℂ, (R.presented ν).d z.val (R.vector ν) = a • R.vector ν := by
  have hv : R.Generates ν (R.presented ν) (R.vector ν) :=
    ⟨(R.presented_kernel ν).ge,R.presented_cyclic ν⟩
  have he : (R.presented ν).d z.val (R.vector ν) ∈ B.spaceAt (R.presented ν) (ν-R.rho) := by
    intro H
    rw [← mul_apply_eq_comp,← map_mul,Subalgebra.mem_center_iff.mp z.prop,
      map_mul,mul_apply_eq_comp,R.highest_weight hv.1 H,map_smul]
  rw [R.line R.lowered R.positive_cartan hv] at he
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp he
  exact ⟨a,ha.symm⟩

theorem scalar_iff (ν : B.Weight) (z : D.U) (a : ℂ) :
    z - algebraMap ℂ D.U a ∈ R.relations ν ↔
      (R.presented ν).d z (R.vector ν) = a • R.vector ν := by
  rw [← R.presented_kernel]
  change (R.presented ν).d (z - algebraMap ℂ D.U a) (R.vector ν) = 0 ↔ _
  rw [map_sub,LinearMap.sub_apply,AlgHom.commutes,sub_eq_zero]
  rfl

end Flag.Roots
end BMSZ.Counting.Continuation.AV
