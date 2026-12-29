import CombUnipotent.Symmetric.MarkedSheetClassParameter

/-! # The cross tensor formula and its descent on the two unitary sheets -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan.SheetClassParameter
open Module Standard Roots BMSZ.UnitaryFock BMSZ.Orbit

variable {n p : ℕ} {g : GroupLabel} {s : Signs} {w : Fin n → ℤ} (hw : Coset p w)

def cross (k : S n) (P : SheetClassParameter g w) : SheetClassParameter g w :=
  ofScalar (SheetParameter.cross hw k P.toScalar)

theorem cross_order (k : S n) (P : SheetClassParameter g w) :
    (cross hw k P).order = k * P.order := rfl

theorem cross_toScalar (k : S n) (P : SheetClassParameter g w) :
    (cross hw k P).toScalar = SheetParameter.cross hw k P.toScalar :=
  toScalar_ofScalar _

theorem plain_cross_tensor (k : S n) (P : SheetClassParameter (false, s) w) (ν : Fin n → ℤ) :
    classTensor (P.triple.Γ ν) ((cross hw k P).triple.Γ ν)
      ((P.x.latticeChar true (P.x.crossExponent true P.x.matchingSigns w P.order (k * P.order) ν)).comp (P.frame.plainEquiv rfl).symm.toMonoidHom) := by
  have h := plain_parameter_tensor hw k P.toScalar ν
  exact (congrArg₂ (fun p r ↦ classTensor p r
      ((P.x.latticeChar true (P.x.crossExponent true P.x.matchingSigns w P.order (k * P.order) ν)).comp (P.frame.plainEquiv rfl).symm.toMonoidHom)) (P.class_at ν)
    (ofScalar_at (SheetParameter.cross hw k P.toScalar) ν)).mpr h

theorem cover_cross_tensor (k : S n) (P : SheetClassParameter (true, s) w) (ν : Fin n → ℤ) :
    classTensor (P.triple.Γ ν) ((cross hw k P).triple.Γ ν)
      ((P.x.latticeChar true (P.x.crossExponent true P.x.matchingSigns w P.order (k * P.order) ν)).comp ((Det.project P.x).comp P.frame.coverEquiv.symm.toMonoidHom)) := by
  have h := cover_parameter_tensor hw k P.toScalar ν
  exact (congrArg₂ (fun p r ↦ classTensor p r
      ((P.x.latticeChar true (P.x.crossExponent true P.x.matchingSigns w P.order (k * P.order) ν)).comp ((Det.project P.x).comp P.frame.coverEquiv.symm.toMonoidHom))) (P.class_at ν)
    (ofScalar_at (SheetParameter.cross hw k P.toScalar) ν)).mpr h

theorem cross_one (P : SheetClassParameter g w) : cross hw 1 P = P := by
  apply (scalarEquiv g w).injective
  change (cross hw 1 P).toScalar = P.toScalar
  rw [cross_toScalar]
  exact sheet_parameter_order_only P.frame P.marks _ _ (one_mul P.order) _ _

theorem cross_mul (k l : S n) (P : SheetClassParameter g w) :
    cross hw (k * l) P = cross hw k (cross hw l P) := by
  apply (scalarEquiv g w).injective
  change (cross hw (k * l) P).toScalar = (cross hw k (cross hw l P)).toScalar
  rw [cross_toScalar, cross_toScalar, cross_toScalar]
  exact sheet_parameter_order_only P.frame P.marks _ _ (mul_assoc k l P.order) _ _

theorem cross_tag (k : S n) (P : SheetClassParameter g w) :
    (cross hw k P).tag = k • P.tag := by
  rw [tag, cross_toScalar]
  exact SheetParameter.cross_tag hw k _

theorem cross_conjugate_iff (k : S n) (P Q : SheetClassParameter g w) :
    (cross hw k P).triple.Conjugate (cross hw k Q).triple ↔
      P.triple.Conjugate Q.triple := by
  rw [conjugate_iff, conjugate_iff, cross_tag, cross_tag, (MulAction.injective k).eq_iff]

@[instance_reducible]
def action (g : GroupLabel) : MulAction (S n) (Classes g w) :=
  classAction _ _ conjugate_iff _ (cross_tag hw)

theorem action_mk (k : S n) (P : SheetClassParameter g w) :
    let := action hw g
    k • Quotient.mk (conjugacy g w) P = Quotient.mk _ (cross hw k P) := rfl

theorem equivariant (k : S n) (z : Classes g w) :
    let := action hw g
    (quotientEquiv g hw (k • z)).val = k • (quotientEquiv g hw z).val :=
  classMove_tag _ _ conjugate_iff _ (cross_tag hw) k z

theorem stabilizer (P : SheetClassParameter g w) :
    let := action hw g
    MulAction.stabilizer (S n) (Quotient.mk (conjugacy g w) P) = P.tag.stab :=
  classStabilizer _ _ conjugate_iff _ (cross_tag hw) (Quotient.mk _ P)

end BMSZ.Counting.Symmetric.Marked.Cartan.SheetClassParameter
