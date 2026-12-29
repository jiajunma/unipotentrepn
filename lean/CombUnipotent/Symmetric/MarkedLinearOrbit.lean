import CombUnipotent.Symmetric.MarkedOrbitInduction
import CombUnipotent.Symmetric.MarkedLinearSign

/-! # The orbit indices and normalizer character in the two linear cases -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.LinearParameter
open Module Standard MulAction Roots

variable {n p : ℕ} {q : Bool} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {X : LinearData q W} {κ : Prop} {w : Fin n → ℤ} (hw : Coset p w)

def stabilizerAt (P : LinearParameter X κ w) : Subgroup (S n) :=
  let := action hw X κ
  MulAction.stabilizer (S n) (Quotient.mk (conjugacy X κ w) P)

theorem stabilizerAt_eq (P : LinearParameter X κ w) : P.stabilizerAt hw = P.tag.stab :=
  P.stabilizer hw

/-- The character on the actual stabilizer first passes to the real Weyl group. -/
def stabilizerSign (P : LinearParameter X κ w) : P.stabilizerAt hw →* ℂ :=
  (Units.coeHom ℂ).comp ((P.x.imaginaryCharacter false).comp
    (P.frame.linear_weyl.toMonoidHom.comp
      (P.realMap.comp (MulEquiv.subgroupCongr (P.stabilizerAt_eq hw)).toMonoidHom)))

theorem stabilizerSign_eq (P : LinearParameter X κ w) (k : P.stabilizerAt hw) :
    P.stabilizerSign hw k = P.tag.imSign false (MulEquiv.subgroupCongr (P.stabilizerAt_eq hw) k) :=
  P.sign _

theorem same_sign (P Q : LinearParameter X κ w) (hc : P.triple.Conjugate Q.triple)
    (k : P.stabilizerAt hw) (l : Q.stabilizerAt hw) (he : k.val = l.val) :
    P.stabilizerSign hw k = Q.stabilizerSign hw l := by
  rw [stabilizerSign_eq, stabilizerSign_eq]
  exact imSign_congr false ((P.conjugate_iff Q).mp hc) _ _ he

abbrev Index (q : Bool) (n : ℕ) := Marked.Classes (n := n) (linearRange q)

variable [FiniteDimensional ℂ W] (hn : finrank ℂ W = n)

def orbitEquiv (X : LinearData q W) (κ : Prop) :
    let := action hw X κ
    Quotient (orbitRel (S n) (Classes X κ w)) ≃ Index q n :=
  let := action hw X κ
  Marked.orbitEquiv (quotientEquiv X κ hn hw) (equivariant hw hn)

theorem represents_iff (r : Index q n → LinearParameter X κ w) :
    let := action hw X κ
    Represents (linearRange q) (fun c ↦ (r c).tag) ↔
      ∀ c, orbitEquiv hw hn X κ (Quotient.mk _ (Quotient.mk _ (r c))) = c :=
  let := action hw X κ
  Marked.represents_iff (quotientEquiv X κ hn hw) (equivariant hw hn)
    (fun c ↦ Quotient.mk _ (r c))

include hn hw in
theorem representatives (X : LinearData q W) (κ : Prop) :
    ∃ r : Index q n → LinearParameter X κ w, Represents (linearRange q) (fun c ↦ (r c).tag) :=
  representatives_exist _ tag fun x ↦ (range_iff X κ hn hw x).mpr

end BMSZ.Counting.Symmetric.Marked.LinearParameter
