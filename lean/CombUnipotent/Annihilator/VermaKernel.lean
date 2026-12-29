import CombUnipotent.Annihilator.VermaRaising
import CombUnipotent.Annihilator.VermaPrimitive
import CombUnipotent.Annihilator.DependentOfKernel
import CombUnipotent.Annihilator.KernelOfDependent

/-! # Singular vectors as dependence among the raising columns
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

open StringOperator

theorem primitive_kernel (ν δ : B.Weight) :
    R.primitiveIn ν (ν - δ) ↔
      ∃ x ∈ Submodule.span ℂ (Set.range (R.weightColumns ν δ)),
        x ≠ 0 ∧ R.raising ν x = 0 := by
  rw [← R.columns_span]
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨x,R.highest_weight h,hx,(R.raising_iff ν x).mpr (fun a _ he ↦ R.kills_highest h a he)⟩
  · rintro ⟨x,hw,hx,h⟩
    refine ⟨x,hx,?_⟩
    simpa only [sub_add_cancel] using R.singular_relations hw ((R.raising_iff ν x).mp h)

theorem primitive_dependent (ν δ : B.Weight) :
    R.primitiveIn ν (ν - δ) ↔
      ¬ LinearIndependent ℂ (R.raising ν ∘ R.weightColumns ν δ) := by
  let : Finite (R.weightIndex δ) := R.finite_exponents R.positive_cartan δ
  let : Fintype (R.weightIndex δ) := Fintype.ofFinite _
  rw [R.primitive_kernel]
  constructor
  · rintro ⟨x,hx,hn,hk⟩
    exact dependent_of_kernel _ _ x hx hn hk
  · exact kernel_of_dependent _ (R.columns_independent ν δ) _

end BMSZ.Counting.Continuation.AV.Flag.Roots
