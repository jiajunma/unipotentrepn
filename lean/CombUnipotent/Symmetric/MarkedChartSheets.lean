import CombUnipotent.Symmetric.MarkedChartComparison
import CombUnipotent.Symmetric.MarkedShiftSheets
import CombUnipotent.Symmetric.MarkedMonomialPullback
import CombUnipotent.Symmetric.MarkedLineIrrep

/-! # Irreducible class families on the ordinary and genuine unitary sheets -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard Standard.UnitaryBlocks BMSZ.UnitaryFock Covariant Covariant.Signature

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {x : Marked n}

section Plain

variable {g : GroupLabel} {C : Basis (Fin n) ℂ (V g)}
  (f : x.UnitaryFrame (signatureSpace g) C) (hg : g.1 = false)
  (a : S n) (w : Fin n → ℤ)

abbrev plainClassFamilies : Type 1 :=
  {Γ // ClassFamily C (fun v : x.motions true ↦ (f.plainEquiv hg) (ray v))
    (tensorFactor C (Sheet.linear g) a)
    (matrixShift (Sheet.linear g) (scalar g)
      (((x.circleGroup true).map (f.plainEquiv hg).toMonoidHom).map
        (Sheet.Lines C).subtype) C a w) 1 1 Γ}

def plainClassEquiv : plainClassFamilies f hg a w ≃
    x.Ordinary true (x.baseWeight true f.signed.matchingSigns w a) :=
  ordinaryClassEquiv C a (x.baseWeight true f.signed.matchingSigns w a)
    (tensorFactor C (Sheet.linear g) a)
    (matrixShift (Sheet.linear g) (scalar g)
      (((x.circleGroup true).map (f.plainEquiv hg).toMonoidHom).map
        (Sheet.Lines C).subtype) C a w) (f.plainEquiv hg)
    (fun β ↦ plain_tensorFactor a β f hg) (plain_differential_iff f hg a w)

theorem plainClassEquiv_apply (Γ : plainClassFamilies f hg a w) (ν : Fin n → ℤ) :
    (plainClassEquiv f hg a w Γ).atWeight (arrange a ν) = f.plainCharacters hg (Γ.val ν) :=
  arrange_character (f.plainEquiv hg) a Γ.val ν

theorem plainClassEquiv_symm (γ : x.Ordinary true (x.baseWeight true f.signed.matchingSigns w a)) (ν : Fin n → ℤ) :
    ((plainClassEquiv f hg a w).symm γ).val ν =
      (FiniteIrrep.line ((γ.atWeight (arrange a ν)).comp (f.plainEquiv hg).symm.toMonoidHom)).classOf :=
  arrange_line_class (f.plainEquiv hg) a γ.atWeight ν

theorem plainClassEquiv_action (Γ : plainClassFamilies f hg a w) (ν : Fin n → ℤ)
    (P : FiniteIrrep (Sheet.Lines C)) (hp : P.classOf = Γ.val ν) (y : x.torus true) (v : P.V) :
    P.act ((f.plainEquiv hg) y) v = (plainClassEquiv f hg a w Γ).atWeight (arrange a ν) y • v :=
  arrange_action (f.plainEquiv hg) a Γ.val ν P hp y v

end Plain

section Cover

variable {s : BMSZ.Orbit.Signs} {C : Basis (Fin n) ℂ (V (true, s))}
  (f : x.UnitaryFrame (signatureSpace (true, s)) C)
  (a : S n) (w : Fin n → ℤ)

abbrev coverClassFamilies : Type 1 :=
  {Γ // ClassFamily C (fun v : x.motions true ↦ f.coverEquiv (Det.up v))
    (tensorFactor C (Sheet.linear (true, s)) a)
    (matrixShift (Sheet.linear (true, s)) (scalar (true, s))
      ((x.circleCover.map f.coverEquiv.toMonoidHom).map
        (Sheet.Lines C).subtype) C a w) (Sheet.flip C) (-1) Γ}

def coverClassEquiv : coverClassFamilies f a w ≃
    x.Genuine (x.baseWeight true f.signed.matchingSigns w a) :=
  coverClassEquivOfChart C a (x.baseWeight true f.signed.matchingSigns w a)
    (tensorFactor C (Sheet.linear (true, s)) a)
    (matrixShift (Sheet.linear (true, s)) (scalar (true, s))
      ((x.circleCover.map f.coverEquiv.toMonoidHom).map
        (Sheet.Lines C).subtype) C a w) f.coverEquiv (Sheet.flip C)
    (fun β ↦ cover_tensorFactor a β f) (cover_differential_iff f a w)
    (Subtype.ext f.cover_deck)

theorem coverClassEquiv_apply (Γ : coverClassFamilies f a w) (ν : Fin n → ℤ) :
    (coverClassEquiv f a w Γ).atWeight (arrange a ν) = f.coverCharacters (Γ.val ν) :=
  arrange_character f.coverEquiv a Γ.val ν

theorem coverClassEquiv_symm (γ : x.Genuine (x.baseWeight true f.signed.matchingSigns w a)) (ν : Fin n → ℤ) :
    ((coverClassEquiv f a w).symm γ).val ν =
      (FiniteIrrep.line ((γ.atWeight (arrange a ν)).comp f.coverEquiv.symm.toMonoidHom)).classOf :=
  arrange_line_class f.coverEquiv a γ.atWeight ν

theorem coverClassEquiv_action (Γ : coverClassFamilies f a w) (ν : Fin n → ℤ)
    (P : FiniteIrrep (Sheet.Lines C)) (hp : P.classOf = Γ.val ν) (y : x.detCover) (v : P.V) :
    P.act (f.coverEquiv y) v = (coverClassEquiv f a w Γ).atWeight (arrange a ν) y • v :=
  arrange_action f.coverEquiv a Γ.val ν P hp y v

end Cover

end BMSZ.Counting.Symmetric.Marked.Cartan
