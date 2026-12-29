import CombUnipotent.Annihilator.PositiveCone
import CombUnipotent.Annihilator.Scalar

/-! # The top line of any cyclic highest weight quotient -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


theorem empty_of_zero (l : List R.positive) (h : R.counts l = 0) : l = [] := by
  cases l with
  | nil => rfl
  | cons a l =>
    have hn : (a::l).count a = 0 := congrFun h a
    simp at hn

theorem line (h : R.Lowered) (d : R.PositiveDirection) {ν : B.Weight}
    {M : Fibre D.U} {v : M.V} (hv : R.Generates ν M v) :
    B.spaceAt M (ν-R.rho) = ℂ ∙ v := by
  obtain ⟨κ,b,p,hb,hp⟩ := R.weight_basis h hv
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr (R.highest_weight hv.1))
  rw [hb.span]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have hn : ν-R.rho-R.total (R.counts (p i.val)) = ν-R.rho := i.prop
  have hz : R.total (R.counts (p i.val)) = 0 := sub_eq_self.mp hn
  change b i.val ∈ ℂ ∙ v
  rw [hp,R.empty_of_zero _ ((R.total_eq_zero d).mp hz)]
  rw [show word R.lower [] = 1 from rfl,map_one,one_apply_eq_self]
  exact Submodule.mem_span_singleton_self v

theorem simple_line (h : R.Lowered) (d : R.PositiveDirection) {ν : B.Weight}
    {M : Fibre D.U} (s : R.IsSimpleQuotient ν M) :
    finrank ℂ (B.spaceAt M (ν-R.rho)) = 1 := by
  obtain ⟨v,hv,he,hg⟩ := s.2
  rw [R.line h d (v := v) ⟨he,hg⟩]
  exact finrank_span_singleton hv

end Flag.Roots

namespace Standards
variable {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

theorem generator_ne (ν : B.Weight) : Z.generator ν ≠ 0 := by
  obtain ⟨v,hv,he,_⟩ := (Z.quotient ν).2
  intro hz
  have hh : (1 : D.U) ∈ R.relations ν := by
    rw [← Z.kernel]
    change (Z.obj ν).d 1 (Z.generator ν) = 0
    rw [hz,map_zero]
  have hv' : (Y.obj (Z.label ν)).d 1 v = 0 := he hh
  exact hv (by simpa using hv')

theorem head_sum (h : R.Lowered) (d : R.PositiveDirection) (ν : B.Weight) :
    ((Z.factors ν).map fun i ↦ finrank ℂ (B.spaceAt (Y.obj i) (ν-R.rho))).sum = 1 := by
  have hv : R.Generates ν (Z.obj ν) (Z.generator ν) := ⟨(Z.kernel ν).ge,Z.cyclic ν⟩
  obtain ⟨κ,b,p,hb,_⟩ := R.weight_basis h hv
  have fd : FiniteDimensional ℂ (B.spaceAt (Z.obj ν) (ν-R.rho)) := by
    rw [R.line h d hv]
    infer_instance
  rw [Flag.series_dimension hb _ fd (Z.series ν),top_inf_eq,R.line h d hv]
  exact finrank_span_singleton (Z.generator_ne ν)

end Standards
end BMSZ.Counting.Continuation.AV
