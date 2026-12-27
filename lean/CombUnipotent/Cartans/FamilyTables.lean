import CombUnipotent.Cartans.FamilyBTable
import CombUnipotent.Cartans.FamilyEvenTable
import CombUnipotent.Cartans.FamilySpTable
import CombUnipotent.Cartans.QuatOrientation

/-! # Computing the six standard Cartan tables from rank and signature -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open Orbit Symbols Continuation
open scoped Classical

variable {xs : DualPart} {s : Analysis.Kind} {z : Signs} {G : Type} [Group G]

/-- The ambient group is the full cross group, including its determinant
condition when present. This is fixed before any source row is queried. -/
def finiteTable (h : DualOrbit xs (root s)) (i : Branch) (D : G ≃* integralPair xs s)
    (hz : Form xs s z) : OrbitTable G := by
  obtain ⟨p,q⟩ := z
  cases s with
  | B => exact CartanB.orbitTable h D (CartanB.coordinateOrder h hz)
  | C => exact CartanSp.orbitTable false D (CartanSp.order _ _)
  | M => exact CartanSp.orbitTable true D (CartanSp.order _ _)
  | D => exact CartanD.orbitTable D (CartanD.ordersD h hz)
  | Cstar => exact CartanQ.CShape.table h i D p q
  | Dstar => exact CartanQ.DShape.table h i D

variable
  (h : DualOrbit xs (root s)) (i : Branch) (D : G ≃* integralPair xs s)
  (hz : Form xs s z)

theorem finite_parameters : (finiteTable h i D hz).Parameters D h i z := by
  obtain ⟨p,q⟩ := z
  cases s with
  | B => exact CartanB.table_parameters h i D (CartanB.coordinateOrder h hz) hz
  | C => exact CartanSp.Symplectic.parameters h i D (CartanSp.order _ _) hz
  | M => exact CartanSp.Genuine.parameters h i D (CartanSp.order _ _) hz
  | D => exact CartanD.parameters h i D (CartanD.ordersD h hz) hz
  | Cstar => exact CartanQ.CShape.parameters h i D hz
  | Dstar => exact CartanQ.DShape.parameters h i D hz

theorem finite_representatives : (finiteTable h i D hz).Representatives D h i z :=
  (finite_parameters h i D hz).representatives

theorem finite_sources : (finiteTable h i D hz).Sources D h i z :=
  (finite_parameters h i D hz).sources

end BMSZ.Counting.Cartans
