import CombUnipotent.Cartans.RealMatrixChamberQuaternionic

/-! # Imaginary chamber products on the six matrix tables -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable.ChamberModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Orbit RealMatrix CartanQ CartanQ.Langlands
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {p q : ℕ} {xs : DualPart} {K : Type} [Group K]

open CartanB CartanSp

def oddRows (h : DualOrbit xs (root .B)) (D : K ≃* integralPair xs .B)
    (o : CartanB.Langlands.Orders xs p q) (d : TypeBModel.Input C p q) :
    (TypeBModel.subgroupTable h D o d).Chambers :=
  fun z ↦ odd (TypeBModel.chamber o z.1)
    (CartanB.Langlands.Chamber.covariant (TypeBModel.chamber o z.1)
      (CartanB.Langlands.positive z.1))
    z.2.out.out.param

def realRows {s : Analysis.Kind} (m : Bool) (D : K ≃* integralPair xs s)
    (o : TypeSpModel.Orders xs s) (d : TypeSpModel.Input C (TypeSpModel.rank xs s)) :
    (TypeSpModel.subgroupTable m D o d).Chambers :=
  fun z ↦ symplectic (TypeSpModel.chamber o z.1)
    (CartanSp.Langlands.fromSpace_covariant (TypeSpModel.chamber o z.1)) z.2.out.out.param

def evenRows (D : K ≃* integralPair xs .D)
    (o : CartanD.OrdersD xs p q) (d : TypeDModel.Input C p q xs) :
    (TypeDModel.orientedTable D o d).Chambers :=
  fun z ↦ orthogonal z.2.out.out.param

def quaternionicC (h : DualOrbit xs (root .Cstar)) (i : Branch)
    (D : K ≃* integralPair xs .Cstar) (d : InC C p q) :
    (CShape.subgroupTable h i D d).Chambers :=
  fun z ↦ quat (z.origin d) (z.start d) z.physical.into _ signC_sq liftC liftC_map liftC_sign

def quaternionicD (h : DualOrbit xs (root .Dstar)) (i : Branch)
    (D : K ≃* integralPair xs .Dstar) (d : InD C (2 * half h + Fintype.card (AxisG xs .Dstar))) :
    (DShape.subgroupTable h i D d).Chambers :=
  fun z ↦ quat (z.origin d) (z.start d) z.physical.into _ (ordinary_sq true)
    liftD liftD_map liftD_sign

end BMSZ.Counting.Cartans.OrbitTable.ChamberModel
