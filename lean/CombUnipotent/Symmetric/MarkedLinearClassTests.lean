import CombUnipotent.Symmetric.MarkedChartLinear
import CombUnipotent.Symmetric.MarkedClassConjugacyTriple
import CombUnipotent.Symmetric.MarkedLinearCross

/-! # Tests on the conjugacy and cross action of linear class families -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked
open BMSZ.Counting.Symmetric.Marked.Cartan BMSZ.Counting.Symmetric.Marked.FiniteIrrep
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Frame
open BMSZ.Counting.Standard BMSZ.Counting.Standard.UnitaryBlocks
open BMSZ.UnitaryFock Covariant Covariant.Signature
open BMSZ.Counting.Roots

theorem linear_parameter_tensor {n : ℕ} {q : Bool} {W : Type} [AddCommGroup W] [Module ℂ W]
    {X : LinearData q W} {w : Fin n → ℤ} {p : ℕ} (hw : Coset p w) (k : S n)
    (P : LinearParameter X (q = true) w) (ν : Fin n → ℤ) :
    classTensor (FiniteIrrep.line (P.triple.χ ν)).classOf
    (FiniteIrrep.line ((LinearParameter.cross hw k P).triple.χ ν)).classOf
    ((P.x.latticeChar false (P.x.crossExponent false (fun _ _ ↦ q = true) w P.family.1 (k * P.family.1) ν)).comp P.frame.linearEquiv.symm.toMonoidHom) := by
  letI : IsMulCommutative P.triple.H :=
    P.frame.linearEquiv.isMulCommutative.mp inferInstance
  refine (classTensor_iff (G := P.triple.H)
    (FiniteIrrep.line (P.triple.χ ν))
    (FiniteIrrep.line ((LinearParameter.cross hw k P).triple.χ ν))
    rfl rfl _).mpr ?_
  refine (FiniteIrrep.class_twist (G := P.triple.H) _ _ _).mpr ?_
  refine (FiniteIrrep.character_line (G := P.triple.H)
    ((LinearParameter.cross hw k P).triple.χ ν)).trans ?_
  rw [FiniteIrrep.character_line (G := P.triple.H) (P.triple.χ ν)]
  exact MonoidHom.ext (fun t ↦ LinearParameter.cross_character hw k P ν t)

end BMSZ.Counting.Symmetric.Marked.Cartan
