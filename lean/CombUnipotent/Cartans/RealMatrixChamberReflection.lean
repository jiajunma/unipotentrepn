import CombUnipotent.Cartans.RealParameterSimpleDirection

/-! # Detecting the imaginary sign by one root of the matrix Cartan -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable.ChamberModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open CartanB CartanB.RootTest CartanB.Langlands CartanB.Langlands.Chamber
variable {W : Type} [Group W] {S : Subgroup W} {χ : S →* ℂ}
  (M : ChamberModel S χ) (w u : W)

abbrev AxesOf := Axis M.t M.s M.r M.A

theorem chart_change : M.chart (w*u) = M.chart u * M.right w⁻¹ := by
  rw [chart,chart,mul_inv_rev,map_mul,← mul_assoc]

theorem comparison : M.compare w u =
    (-1 : ℂ) ^ changes M.o (M.chart u * M.right w⁻¹) (M.chart u) M.axial := by
  rw [changes_eq,← M.chart_change]
  rfl

variable (a b : M.AxesOf) (plus : Bool)

theorem compare_axis (h : M.axial = true) (ha : endAxis M.o a)
    (hw : M.right w⁻¹ = SignedPerm.flip a) :
    M.compare w u = if Short (RootTest.conjugation _ _ _ _) (-1)
        ((M.chart u).π a) then -1 else 1 := by
  rw [M.comparison,hw,h]
  exact axis_comparison _ _ _ ha

theorem compare_pair (ho : lastPair M.o a b plus)
    (ha : plus = true → M.axial = false) (hw : M.right w⁻¹ = simpleSwap a b plus) :
    M.compare w u = if Long (RootTest.conjugation _ _ _ _) (-1)
        ((M.chart u).π a) ((M.chart u).π b)
        (rootCoefficient (M.chart u) a b plus) then -1 else 1 := by
  rw [M.comparison,hw]
  exact root_comparison _ _ _ _ _ _ ho ha

end BMSZ.Counting.Cartans.OrbitTable.ChamberModel
