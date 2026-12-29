import CombUnipotent.Annihilator.TensorMultiplicity
import CombUnipotent.Annihilator.CharacterFaithful
import CombUnipotent.Annihilator.ProfileShift

/-! # The character of an actual product, including repeated weights -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace Standards
variable (Z : Standards R Y)
open Flag.Roots
variable (P : Products T Y.obj)

theorem normalized_shifts (s : Multiset Q.Q) (M : Fibre D.U) (μ : B.Weight) :
    (((s.map fun β ↦ finrank ℂ (B.spaceAt M (μ-R.rho-β.val))).sum : ℕ) : ℂ) =
      (s.map fun β ↦ R.profile M (μ-β.val)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Nat.cast_add,Multiset.map_cons,
      Multiset.sum_cons,ih,show μ-R.rho-a.val = μ-a.val-R.rho by abel]
    rfl

include Z in
theorem character_irr (f : T.F) (i : I) :
    R.character Y (P.tensor f (irrBasis I i)) =
      shifts Q (T.character f) (R.character Y (irrBasis I i)) := by
  funext μ
  rw [P.tensor_irr,R.character_class,P.tensor_multiplicity f i (Y.belongs i).2
    Z.simple_discrete,R.character_simple,Tensors.character,shifts_sum]
  exact normalized_shifts (R := R) (Q := Q) _ _ _

include Z in
theorem tensor_character (f : T.F) (g : KGroup I) :
    R.character Y (P.tensor f g) = shifts Q (T.character f) (R.character Y g) := by
  have he : (R.character Y).comp (P.tensor f) =
      (shifts Q (T.character f)).comp (R.character Y) :=
    (irrBasis I).ext (Z.character_irr P f)
  exact LinearMap.congr_fun he g

theorem shifted_profile (s : Multiset Q.Q) (ν μ : B.Weight) :
    R.character Y ((s.map fun β ↦ Z.verma (ν+β.val)).sum) μ =
      (s.map fun β ↦ R.partitionFunction ν (μ-β.val)).sum := by
  have : BMSZ.LocalAssumptions.OrdinaryBasis R := ⟨R.verma_pbw⟩
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons,
      map_add,Pi.add_apply,ih,Z.verma_profile R.positive_cartan]
    simp only [partitionFunction,show ν+a.val-μ = ν-(μ-a.val) by abel]

/-- All normalized weights and arbitrary admissible lattices. -/
theorem tensor_identity : Z.TensorIdentity P := by
  have : BMSZ.LocalAssumptions.OrdinaryBasis R := ⟨R.verma_pbw⟩
  intro f ν
  apply Z.faithful_character
  funext μ
  rw [Z.tensor_character P,Z.verma_profile R.positive_cartan,Tensors.character,
    shifts_sum,Z.shifted_profile]


end Standards
end BMSZ.Counting.Continuation.AV
