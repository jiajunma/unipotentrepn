import CombUnipotent.Annihilator.VermaProfile

/-! # Multiplicities and the product of root differences on the Grothendieck group -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D} {I : Type} {Y : HighestLabels B I}

namespace Flag.Roots
variable (R : B.Roots)

def character (Y : HighestLabels B I) : KGroup I →ₗ[ℂ] (B.Weight → ℂ) :=
  (irrBasis I).constr ℂ fun i ↦ R.profile (Y.obj i)

theorem character_simple (i : I) :
    R.character Y (irrBasis I i) = R.profile (Y.obj i) := by
  rw [character,Basis.constr_basis]

theorem character_class (l : List I) (μ : B.Weight) :
    R.character Y (classOf l) μ = ((l.map fun i ↦ finrank ℂ
      (B.spaceAt (Y.obj i) (μ-R.rho))).sum : ℕ) := by
  induction l with
  | nil => simp [classOf]
  | cons j l ih =>
    rw [show classOf (j::l) = irrBasis I j + classOf l by
      rw [classOf,List.map_cons,List.sum_cons]; rfl]
    rw [map_add,Pi.add_apply,R.character_simple,ih,List.map_cons,List.sum_cons,Nat.cast_add]
    rfl

end Flag.Roots

namespace Standards
variable {R : B.Roots} (Z : Standards R Y) [A : BMSZ.LocalAssumptions.OrdinaryBasis R]

theorem verma_profile (d : R.PositiveDirection) (ν : B.Weight) :
    R.character Y (Z.verma ν) = R.partitionFunction ν := by
  have e := A.monomials ν (Z.obj ν) (Z.generator ν) (Z.kernel ν) (Z.cyclic ν)
  obtain ⟨b,hb⟩ := Z.eigenbasis ν
  funext μ
  obtain ⟨fd,he⟩ := R.profile_of_words d (Z.kernel ν).ge e μ
  rw [verma,R.character_class,Flag.series_dimension hb _ fd (Z.series ν),top_inf_eq]
  exact he

theorem verma_difference (d : R.PositiveDirection) (ν μ : B.Weight) :
    R.denominator (R.character Y (Z.verma ν)) μ = if μ = ν then 1 else 0 := by
  rw [Z.verma_profile d ν,R.denominator_partition d]

end Standards
end BMSZ.Counting.Continuation.AV
