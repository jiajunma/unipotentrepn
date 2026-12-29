import CombUnipotent.Symmetric.MarkedOrbitInduction
import CombUnipotent.Symmetric.MarkedSheetSign

/-! # Unitary cross orbits and signs from the real normalizer quotient -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.SheetParameter
open MulAction BMSZ.Orbit BMSZ.UnitaryFock Roots

variable {n p : ℕ} {g : GroupLabel} {w : Fin n → ℤ} (hw : Coset p w)

def stabilizerAt (P : SheetParameter g w) : Subgroup (S n) :=
  let := action hw g
  MulAction.stabilizer (S n) (Quotient.mk (conjugacy g w) P)

theorem stabilizerAt_eq (P : SheetParameter g w) : P.stabilizerAt hw = P.tag.stab :=
  P.stabilizer hw

def stabilizerSign (P : SheetParameter g w) : P.stabilizerAt hw →* ℂ :=
  (Units.coeHom ℂ).comp ((P.x.imaginaryCharacter true).comp
    ((Subgroup.inclusion P.frame.signed.stab_le).comp
      (P.frame.sheet_weyl.toMonoidHom.comp (P.realEquiv.toMonoidHom.comp
        (MulEquiv.subgroupCongr (P.stabilizerAt_eq hw)).toMonoidHom))))

theorem stabilizerSign_eq (P : SheetParameter g w) (k : P.stabilizerAt hw) :
    P.stabilizerSign hw k = P.tag.imSign true (MulEquiv.subgroupCongr (P.stabilizerAt_eq hw) k) :=
  P.sign _

theorem same_sign (P Q : SheetParameter g w) (hc : P.triple.Conjugate Q.triple)
    (k : P.stabilizerAt hw) (l : Q.stabilizerAt hw) (he : k.val = l.val) :
    P.stabilizerSign hw k = Q.stabilizerSign hw l := by
  rw [stabilizerSign_eq, stabilizerSign_eq]
  exact imSign_congr true ((P.conjugate_iff Q).mp hc) _ _ he

variable {U : Marked n → Prop} (η : ∀ x, sheetRange g p x ↔ U x)

def identify : Classes g w ≃ Subtype U :=
  (quotientEquiv g hw).trans (Equiv.subtypeEquivRight η)

theorem identify_equivariant (k : S n) (z : Classes g w) :
    let := action hw g
    (identify hw η (k • z)).val = k • (identify hw η z).val :=
  equivariant hw k z

def orbitEquiv :
    let := action hw g
    Quotient (orbitRel (S n) (Classes g w)) ≃ Marked.Classes U :=
  let := action hw g
  Marked.orbitEquiv (identify hw η) (identify_equivariant hw η)

theorem represents_iff (r : Marked.Classes U → SheetParameter g w) :
    let := action hw g
    Represents U (fun c ↦ (r c).tag) ↔
      ∀ c, orbitEquiv hw η (Quotient.mk _ (Quotient.mk _ (r c))) = c :=
  let := action hw g
  Marked.represents_iff (identify hw η) (identify_equivariant hw η)
    (fun c ↦ Quotient.mk _ (r c))

include hw η in
theorem representatives :
    ∃ r : Marked.Classes U → SheetParameter g w, Represents U (fun c ↦ (r c).tag) :=
  representatives_exist _ tag fun x hx ↦ (range_iff g hw x).mpr ((η x).mpr hx)

end BMSZ.Counting.Symmetric.Marked.SheetParameter
