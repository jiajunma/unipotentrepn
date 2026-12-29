import CombUnipotent.Symmetric.MarkedLinearQuotient

/-! # The cross action on conjugacy classes for the linear groups -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.LinearParameter
open Module Standard Roots

variable {n p : ℕ} {q : Bool} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {X : LinearData q W} {κ : Prop} {w : Fin n → ℤ} (hw : Coset p w)

def cross (g : S n) (P : LinearParameter X κ w) : LinearParameter X κ w :=
  let := P.x.ordinaryAction false (fun _ _ ↦ κ) hw
  { P with family := g • P.family }

theorem cross_order (g : S n) (P : LinearParameter X κ w) :
    (cross hw g P).triple.order = g * P.triple.order := rfl

theorem cross_character (g : S n) (P : LinearParameter X κ w) (ν : Fin n → ℤ)
    (t : P.triple.H) :
    (cross hw g P).triple.χ ν t = P.triple.χ ν t *
      P.x.latticeChar false
        (P.x.crossExponent false (fun _ _ ↦ κ) w P.family.1 (g * P.family.1) ν)
        (P.frame.linearEquiv.symm t) := by
  change (P.family.2.cross hw (g * P.family.1)).atWeight
    (arrange (g * P.family.1) ν) (P.frame.linearEquiv.symm t) = _
  rw [P.family.2.cross_formula hw]
  rfl

theorem cross_tag (g : S n) (P : LinearParameter X κ w) :
    (cross hw g P).tag = g • P.tag :=
  linear_equivariant hw g P.family

theorem cross_conjugate_iff (g : S n) (P Q : LinearParameter X κ w) :
    (cross hw g P).triple.Conjugate (cross hw g Q).triple ↔ P.triple.Conjugate Q.triple := by
  rw [conjugate_iff, conjugate_iff, cross_tag, cross_tag, (MulAction.injective g).eq_iff]

@[instance_reducible]
def action (X : LinearData q W) (κ : Prop) : MulAction (S n) (Classes X κ w) :=
  classAction _ _ conjugate_iff _ (cross_tag hw)

theorem action_mk (g : S n) (P : LinearParameter X κ w) :
    let := action hw X κ
    g • (Quotient.mk (conjugacy X κ w) P) = Quotient.mk _ (cross hw g P) := rfl

theorem equivariant [FiniteDimensional ℂ W] (hn : finrank ℂ W = n)
    (g : S n) (z : Classes X κ w) :
    let := action hw X κ
    (quotientEquiv X κ hn hw (g • z)).val = g • (quotientEquiv X κ hn hw z).val :=
  classMove_tag _ _ conjugate_iff _ (cross_tag hw) g z

theorem stabilizer (P : LinearParameter X κ w) :
    let := action hw X κ
    MulAction.stabilizer (S n) (Quotient.mk (conjugacy X κ w) P) = P.tag.stab :=
  classStabilizer _ _ conjugate_iff _ (cross_tag hw) (Quotient.mk _ P)

end BMSZ.Counting.Symmetric.Marked.LinearParameter
