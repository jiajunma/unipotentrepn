import CombUnipotent.Symmetric.MarkedLinearClassParameter

/-! # The cross tensor formula and its descent on the real and quaternionic quotients -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan.LinearClassParameter
open Module Standard Roots

variable {n p : ℕ} {q : Bool} {W : Type} [AddCommGroup W] [Module ℂ W]
  {X : LinearData q W} {w : Fin n → ℤ} (hw : Coset p w)

def cross (k : S n) (P : LinearClassParameter X w) : LinearClassParameter X w :=
  ofScalar (LinearParameter.cross hw k P.toScalar)

theorem cross_order (k : S n) (P : LinearClassParameter X w) :
    (cross hw k P).order = k * P.order := rfl

theorem cross_toScalar (k : S n) (P : LinearClassParameter X w) :
    (cross hw k P).toScalar = LinearParameter.cross hw k P.toScalar :=
  toScalar_ofScalar _

theorem cross_tensor (k : S n) (P : LinearClassParameter X w) (ν : Fin n → ℤ) :
    classTensor (P.triple.Γ ν) ((cross hw k P).triple.Γ ν)
      ((P.x.latticeChar false (P.x.crossExponent false (fun _ _ ↦ q = true) w P.order (k * P.order) ν)).comp P.frame.linearEquiv.symm.toMonoidHom) := by
  have h := linear_parameter_tensor hw k P.toScalar ν
  exact (congrArg₂ (fun p r ↦ classTensor p r
      ((P.x.latticeChar false (P.x.crossExponent false (fun _ _ ↦ q = true) w P.order (k * P.order) ν)).comp P.frame.linearEquiv.symm.toMonoidHom)) (P.class_at ν)
    (ofScalar_at (LinearParameter.cross hw k P.toScalar) ν)).mpr h

theorem cross_one (P : LinearClassParameter X w) : cross hw 1 P = P := by
  apply (scalarEquiv X w).injective
  change (cross hw 1 P).toScalar = P.toScalar
  rw [cross_toScalar]
  exact linear_parameter_cross_one hw _

theorem cross_mul (k l : S n) (P : LinearClassParameter X w) :
    cross hw (k * l) P = cross hw k (cross hw l P) := by
  apply (scalarEquiv X w).injective
  change (cross hw (k * l) P).toScalar = (cross hw k (cross hw l P)).toScalar
  rw [cross_toScalar, cross_toScalar, cross_toScalar]
  exact linear_parameter_cross_mul hw k l _

theorem cross_tag (k : S n) (P : LinearClassParameter X w) :
    (cross hw k P).tag = k • P.tag := by
  rw [tag, cross_toScalar]
  exact LinearParameter.cross_tag hw k _

theorem cross_conjugate_iff (k : S n) (P Q : LinearClassParameter X w) :
    (cross hw k P).triple.Conjugate (cross hw k Q).triple ↔
      P.triple.Conjugate Q.triple := by
  rw [conjugate_iff, conjugate_iff, cross_tag, cross_tag, (MulAction.injective k).eq_iff]

@[instance_reducible]
def action (X : LinearData q W) : MulAction (S n) (Classes X w) :=
  classAction _ _ conjugate_iff _ (cross_tag hw)

theorem action_mk (k : S n) (P : LinearClassParameter X w) :
    let := action hw X
    k • Quotient.mk (conjugacy X w) P = Quotient.mk _ (cross hw k P) := rfl

theorem equivariant [FiniteDimensional ℂ W] (hn : finrank ℂ W = n) (k : S n) (z : Classes X w) :
    let := action hw X
    (quotientEquiv X hn hw (k • z)).val = k • (quotientEquiv X hn hw z).val :=
  classMove_tag _ _ conjugate_iff _ (cross_tag hw) k z

theorem stabilizer (P : LinearClassParameter X w) :
    let := action hw X
    MulAction.stabilizer (S n) (Quotient.mk (conjugacy X w) P) = P.tag.stab :=
  classStabilizer _ _ conjugate_iff _ (cross_tag hw) (Quotient.mk _ P)

end BMSZ.Counting.Symmetric.Marked.Cartan.LinearClassParameter
