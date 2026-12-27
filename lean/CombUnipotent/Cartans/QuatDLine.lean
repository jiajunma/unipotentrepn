import CombUnipotent.Cartans.QuatPhysical

/-! # The quaternionic orthogonal subgroup in its paired orientation -/

noncomputable section

namespace BMSZ.Counting.CartanQ
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Cartans Roots Diagonal Representation
variable {u t k : ℕ}

abbrev Joint (u t k : ℕ) :=
  Wreath.joint (Letters u) (dSource t k).K

/-- The orbit line of the simultaneous parity subgroup, induced from
the two separately even embeddings. -/
def lineD (u t k : ℕ) : Line (Joint u t k) :=
  ((starLine u).prod (dLine t k)).along (bothEven _ _) both_injective

def physicalD (u t k : ℕ) :
    Physical (Fin u) (Fin t) (permute (I := Fin k)) (ordinary true) (lineD u t k) where
  into := (Wreath.joint _ _).subtype
  inj := Subtype.val_injective
  small := Equiv.refl _
  square _ := rfl
  sign z := (sign_merge (ordinary true)
    (show H (Fin u) × H (Fin t) × Perm (Fin k) from z)).symm

theorem stab_D (u t k : ℕ) :
    (realMap (Fin u ⊕ Fin t) (permute (I := Fin k))).range.comap
      ((block (letters (Fin u) (Fin t) (Fin k))).comp (Joint u t k).subtype) =
      (lineD u t k).incl.range :=
  (physicalD u t k).subgroup

theorem sign_D (z : (lineD u t k).K) (w : H (Fin u ⊕ Fin t) × Perm (Fin k))
    (h : block (letters _ _ _) ((lineD u t k).incl z).val = realMap _ permute w) :
    (lineD u t k).sign z = imaginary _ (ordinary true) w :=
  (physicalD u t k).return_sign (fun _ _ he ↦ congrArg SignedPerm.π he) z w h

theorem lineD_sq (z : (lineD u t k).K) :
    (lineD u t k).sign z * (lineD u t k).sign z = 1 :=
  (physicalD u t k).quadratic (ordinary_sq true) z

theorem induced_D (u t k : ℕ) :
    (lineD u t k).induced.character =
      (ind (bothEven (Letters u) (dSource t k).K)
        (outer (pairedInduction u) (dInduction t k))).character :=
  Line.through_product (starLine u) (dLine t k) _ _

end BMSZ.Counting.CartanQ
