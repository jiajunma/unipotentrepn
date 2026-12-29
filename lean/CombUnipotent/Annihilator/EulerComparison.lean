import CombUnipotent.Annihilator.EulerProfile
import CombUnipotent.Annihilator.SingleDifference
import CombUnipotent.Annihilator.ReflectedPartitions

/-! # Additivity and the reflected Verma character without a derived functor -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace Standards
variable (Z : Standards R Y)

/-- The character comparison for a sum of the indicated simple complexes. -/
theorem euler_sum (a : R.simples) (C : Z.Twisting a) (l : List I) (μ : B.Weight) :
    R.difference [a.val] (R.character Y (l.map fun i ↦ (C.onSimple i).euler).sum)
      (R.reflect a.val μ) = R.difference [a.val] (R.character Y (classOf l)) μ := by
  induction l with
  | nil => simp [classOf]
  | cons i l ih =>
    have he := (C.onSimple i).euler_difference Z (Z.simple_discrete i) μ
    simp only [classOf,List.map_cons,List.sum_cons,map_add,Pi.add_apply,R.character_simple]
    exact congrArg₂ (· + ·) he ih

theorem twist_additivity : Z.TwistAdditivity := by
  intro a C ν
  apply Z.faithful_step a.val
  funext ξ
  obtain ⟨μ,rfl⟩ := (R.reflect a.val).surjective ξ
  have hs := Z.standard_discrete ν
  rw [LinearMap.comp_apply,LinearMap.comp_apply,Z.euler_sum,
    (C.onVerma ν).euler_difference Z hs,R.series_character hs (Z.series ν)]

theorem twist_verma : Z.TwistVerma := by
  have : BMSZ.LocalAssumptions.OrdinaryBasis R := ⟨R.verma_pbw⟩
  intro a C ν
  apply Z.faithful_step a.val
  funext ξ
  obtain ⟨μ,rfl⟩ := (R.reflect a.val).surjective ξ
  have hs := Z.standard_discrete ν
  rw [LinearMap.comp_apply,LinearMap.comp_apply,
    (C.onVerma ν).euler_difference Z hs,← R.series_character hs (Z.series ν)]
  change R.difference [a.val] (R.character Y (Z.verma ν)) μ =
    R.difference [a.val] (R.character Y (Z.verma (R.reflect a.val ν))) (R.reflect a.val μ)
  rw [Z.verma_profile R.positive_cartan,Z.verma_profile R.positive_cartan,
    R.reflect_difference]

/-- Only existence of the complexes remains in the twisting input. -/
theorem twisting_of_existence (h : Z.TwistExistence) : BMSZ.LocalAssumptions.Twisting Z :=
  ⟨h,Z.twist_additivity,Z.twist_verma⟩

end Standards
end BMSZ.Counting.Continuation.AV
