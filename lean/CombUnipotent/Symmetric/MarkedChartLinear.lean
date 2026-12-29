import CombUnipotent.Symmetric.MarkedChartComparison
import CombUnipotent.Symmetric.MarkedShiftLinear
import CombUnipotent.Symmetric.MarkedMonomialPullback
import CombUnipotent.Symmetric.MarkedLineIrrep

/-! # Irreducible class families on linear and unitary line centralizers -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard Frame

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {x : Marked n} {W : Type} [AddCommGroup W] [Module ℂ W]
  {B : Basis (Fin n) ℂ W}

section Linear

variable {q : Bool} {X : LinearData q W} (f : x.LinearFrame X B)
  (a : S n) (w : Fin n → ℤ)

abbrev linearClassFamilies : Type 1 :=
  letI := matrixTopology B
  {Γ // ClassFamily B (fun v : x.motions false ↦ f.linearEquiv (ray v))
    (tensorFactor B X.group.subtype a)
    (matrixShift X.group.subtype 1
      (((x.circleGroup false).map f.linearEquiv.toMonoidHom).map
        (lineGroup B X.group.subtype).subtype) B a w) 1 1 Γ}

def linearClassEquiv : linearClassFamilies f a w ≃
    x.Ordinary false (x.baseWeight false (fun _ _ ↦ q = true) w a) :=
  letI := matrixTopology B
  ordinaryClassEquiv B a (x.baseWeight false (fun _ _ ↦ q = true) w a)
    (tensorFactor B X.group.subtype a)
    (matrixShift X.group.subtype 1
      (((x.circleGroup false).map f.linearEquiv.toMonoidHom).map
        (lineGroup B X.group.subtype).subtype) B a w) f.linearEquiv
    (fun β ↦ linear_tensorFactor a β f) (linear_differential_iff f a w)

theorem linearClassEquiv_apply (Γ : linearClassFamilies f a w) (ν : Fin n → ℤ) :
    (linearClassEquiv f a w Γ).atWeight (arrange a ν) = f.linearCharacters (Γ.val ν) :=
  arrange_character f.linearEquiv a Γ.val ν

theorem linearClassEquiv_symm (γ : x.Ordinary false (x.baseWeight false (fun _ _ ↦ q = true) w a)) (ν : Fin n → ℤ) :
    ((linearClassEquiv f a w).symm γ).val ν =
      (FiniteIrrep.line ((γ.atWeight (arrange a ν)).comp f.linearEquiv.symm.toMonoidHom)).classOf :=
  arrange_line_class f.linearEquiv a γ.atWeight ν

theorem linearClassEquiv_action (Γ : linearClassFamilies f a w) (ν : Fin n → ℤ)
    (P : FiniteIrrep (lineGroup B X.group.subtype)) (hp : P.classOf = Γ.val ν) (y : x.torus false) (v : P.V) :
    P.act (f.linearEquiv y) v = (linearClassEquiv f a w Γ).atWeight (arrange a ν) y • v :=
  arrange_action f.linearEquiv a Γ.val ν P hp y v

end Linear

section Unitary

variable [FiniteDimensional ℂ W] {X : UnitaryData W} (f : x.UnitaryFrame X B)
  (a : S n) (w : Fin n → ℤ)

abbrev unitaryClassFamilies : Type 1 :=
  letI := matrixTopology B
  {Γ // ClassFamily B (fun v : x.motions true ↦ f.unitaryEquiv (ray v))
    (tensorFactor B X.group.subtype a)
    (matrixShift X.group.subtype 1
      (((x.circleGroup true).map f.unitaryEquiv.toMonoidHom).map
        (lineGroup B X.group.subtype).subtype) B a w) 1 1 Γ}

def unitaryClassEquiv : unitaryClassFamilies f a w ≃
    x.Ordinary true (x.baseWeight true f.signed.matchingSigns w a) :=
  letI := matrixTopology B
  ordinaryClassEquiv B a (x.baseWeight true f.signed.matchingSigns w a)
    (tensorFactor B X.group.subtype a)
    (matrixShift X.group.subtype 1
      (((x.circleGroup true).map f.unitaryEquiv.toMonoidHom).map
        (lineGroup B X.group.subtype).subtype) B a w) f.unitaryEquiv
    (fun β ↦ unitary_tensorFactor a β f) (unitary_differential_iff f a w)

theorem unitaryClassEquiv_apply (Γ : unitaryClassFamilies f a w) (ν : Fin n → ℤ) :
    (unitaryClassEquiv f a w Γ).atWeight (arrange a ν) = f.unitaryCharacters (Γ.val ν) :=
  arrange_character f.unitaryEquiv a Γ.val ν

theorem unitaryClassEquiv_symm (γ : x.Ordinary true (x.baseWeight true f.signed.matchingSigns w a)) (ν : Fin n → ℤ) :
    ((unitaryClassEquiv f a w).symm γ).val ν =
      (FiniteIrrep.line ((γ.atWeight (arrange a ν)).comp f.unitaryEquiv.symm.toMonoidHom)).classOf :=
  arrange_line_class f.unitaryEquiv a γ.atWeight ν

theorem unitaryClassEquiv_action (Γ : unitaryClassFamilies f a w) (ν : Fin n → ℤ)
    (P : FiniteIrrep (lineGroup B X.group.subtype)) (hp : P.classOf = Γ.val ν) (y : x.torus true) (v : P.V) :
    P.act (f.unitaryEquiv y) v = (unitaryClassEquiv f a w Γ).atWeight (arrange a ν) y • v :=
  arrange_action f.unitaryEquiv a Γ.val ν P hp y v

end Unitary

end BMSZ.Counting.Symmetric.Marked.Cartan
