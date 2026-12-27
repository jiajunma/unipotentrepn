import CombUnipotent.Cartans.StabilizerCharts
import CombUnipotent.Cartans.Faithful
import CombUnipotent.Specht.CartanCoordinatesAction
import CombUnipotent.Specht.CartanRestrictionD

/-! # The actual inducing line on the quotient of a real matrix stabilizer -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

namespace EvenReal

open Wreath.TypeD Wreath.TypeD.Lines
attribute [local instance] even_normal

variable (t s r c d : ℕ)

abbrev MatStab := colourGroup t s r c d ⧸ (colourProjection t s r c d).ker

local instance finiteMat : Finite (MatStab t s r c d) :=
  Finite.of_equiv _ (colourQuotient t s r c d).symm.toEquiv

def source : Line (SignedPerm (TypeD.Coordinates t s r c d)) where
  K := Factors false t s r c d
  incl := embed false t s r c d
  inj := by
    apply Cartans.join_inj Subtype.val_injective
    exact Cartans.join_inj (Cartans.join_inj Function.injective_id Function.injective_id)
      (Cartans.join_inj Subtype.val_injective Subtype.val_injective)
  sign := TypeD.inducing false t s r c d

abbrev full := (source t s r c d).row (even _)

/-- The induction on the matrix quotient for the Cartan orientation of b. -/
def real (b : SignedPerm (TypeD.Coordinates t s r c d)) :=
  (source t s r c d).inducedOrbit (even _) (colourQuotient t s r c d) b

variable {t s r c d}
  (x : colourGroup t s r c d) (b : SignedPerm (TypeD.Coordinates t s r c d))

theorem projection_mk :
    inclusion t s r c d (colourQuotient t s r c d (QuotientGroup.mk x)) =
      projection t s r _ x.val := by
  let e := MonoidHom.ofInjective (inclusion_injective (t := t) (s := s) (r := r) (c := c) (d := d))
  exact congrArg Subtype.val (e.apply_symm_apply (colourProjection t s r c d x))

theorem incl_mk :
    ((real t s r c d b).line.incl (QuotientGroup.mk x)).val =
      b * normalMap t s r _ (projection t s r _ x.val).val * b⁻¹ := by
  rw [← projection_mk]
  change _ = b * normalMap t s r _ (merge t s r c d _) * b⁻¹
  rw [merge_map]
  rfl

theorem sign_mk :
    (real t s r c d b).line.sign (QuotientGroup.mk x) =
      imaginaryProduct (projection t s r _ x.val).val := by
  rw [← projection_mk]
  exact (imaginary_inducing _).symm

end EvenReal

end BMSZ.Counting.Cartans
