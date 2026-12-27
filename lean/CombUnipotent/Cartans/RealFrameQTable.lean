import CombUnipotent.Cartans.RealFrameQLines
import CombUnipotent.Cartans.FamilyPacket

/-! # The two actual subgroup tables before passage to packet coordinates -/

noncomputable section

namespace BMSZ.Counting.CartanQ
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Orbit Cartans Langlands
open CartanSp (AxisG)
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {p q : ℕ} {xs : DualPart} {W : Type} [Group W]

namespace CShape
variable (h : DualOrbit xs (root .Cstar)) (i : Branch) (D : W ≃* integralPair xs .Cstar)
  (d : InC C p q)

def subgroupTable : OrbitTable W :=
  letI := Fintype.ofFinite (Shapes h p q)
  Entry.table ((incl h i).comp D.toMonoidHom) ((incl_inj h i).comp D.injective)
    (actual (u := half h) (G := AxisG xs .Cstar) d)

theorem subgroup_eq : subgroupTable h i D d = table h i D p q := by
  let _ := Fintype.ofFinite (Shapes h p q)
  exact Entry.table_eq _ _ _ _ _ (actual_eq d)

end CShape

namespace DShape
variable (h : DualOrbit xs (root .Dstar)) (i : Branch) (D : W ≃* integralPair xs .Dstar)
  (d : InD C (2 * half h + Fintype.card (AxisG xs .Dstar)))

def subgroupTable : OrbitTable W :=
  letI := Fintype.ofFinite (Shapes h)
  Entry.table ((incl h i).comp D.toMonoidHom) ((incl_inj h i).comp D.injective)
    (actual (u := half h) (G := AxisG xs .Dstar) d)

theorem subgroup_eq : subgroupTable h i D d = table h i D := by
  let _ := Fintype.ofFinite (Shapes h)
  exact Entry.table_eq _ _ _ _ _ (actual_eq d)

end DShape

end BMSZ.Counting.CartanQ
