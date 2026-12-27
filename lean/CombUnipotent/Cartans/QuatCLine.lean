import CombUnipotent.Cartans.QuatDLine

/-! # The quaternionic symplectic line in the full signed group -/

noncomputable section

namespace BMSZ.Counting.CartanQ
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Cartans Roots Diagonal Representation Sum
variable {u t s r : ℕ}

abbrev cSource (t s r : ℕ) := cDatum (t,(s,r),())

abbrev Full (u t s r : ℕ) := Cross (Letters u) (cSource t s r).K

def lineC (u t s r : ℕ) : Line (Full u t s r) :=
  ((starLine u).prod (lineOf (cSource t s r) (inducing_inj _ _ _))).along
    (Extension.first _ _) (prod_inj Subtype.val_injective Function.injective_id)

def regroup (t s r : ℕ) : (cSource t s r).K ≃ Letters t ⊕ Planes s r :=
  sumAssoc _ _ _

def reorient (t s r : ℕ) :
    SignedPerm (cSource t s r).K ≃* SignedPerm (Letters t ⊕ Planes s r) :=
  (signedCongr (regroup t s r)).trans
    (MulAut.conj (blocks (alternate (Fin t),(1 : SignedPerm (Planes s r)))))

theorem paired_compact (x : (cSource t s r).G) :
    reorient t s r ((cSource t s r).incl x) =
      realMap _ blocks (x.1.1,(x.1.2,x.2)) := by
  have he : rename (regroup t s r) ((cSource t s r).incl x) =
      blocks (x.1.1.val,blocks (x.1.2,x.2)) := by
    refine SignedPerm.ext (Equiv.ext ?_) (funext ?_) <;> rintro (_|_|_) <;> rfl
  change blocks _ * rename _ _ * (blocks _)⁻¹ = _
  rw [he,← map_inv,← map_mul,← map_mul]
  exact congrArg blocks (Prod.ext rfl (by simp))

def fullEquiv (u t s r : ℕ) :
    Full u t s r ≃* FrameGroup (Fin u) (Fin t) (Planes s r) :=
  (MulEquiv.refl _).prodCongr (reorient t s r)

def physicalC (u t s r : ℕ) :
    Physical (Fin u) (Fin t) blocks (signC s r) (lineC u t s r) where
  into := (fullEquiv u t s r).toMonoidHom
  inj := (fullEquiv u t s r).injective
  small :=
    { toFun := fun z ↦ (z.1,z.2.1.1,z.2.1.2,z.2.2)
      invFun := fun z ↦ (z.1,((z.2.1,z.2.2.1),z.2.2.2))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  square z := Prod.ext rfl (paired_compact z.2)
  sign z := by
    rw [sign_merge]
    change eta z.1 * (eta z.2.1.1 * Wreath.factor true true z.2.1.2 *
        Wreath.factor true true z.2.2) = eta z.1 * (eta z.2.1.1 *
        (Wreath.factor true true z.2.1.2 * Wreath.factor true true z.2.2))
    rw [mul_assoc (eta z.2.1.1)]

theorem lineC_sq (z : (lineC u t s r).K) :
    (lineC u t s r).sign z * (lineC u t s r).sign z = 1 :=
  (physicalC u t s r).quadratic signC_sq z

theorem induced_C (u t s r : ℕ) :
    (lineC u t s r).induced.character =
      (ind (Extension.first (Letters u) (cSource t s r).K)
        (outer (pairedInduction u)
          (ind (cSource t s r).incl (characterLine (cSource t s r).χ)))).character :=
  Line.through_product (starLine u)
    (lineOf (cSource t s r) (inducing_inj _ _ _)) _ _

end BMSZ.Counting.CartanQ
