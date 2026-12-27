import CombUnipotent.Cartans.RealFrameDIndex
import CombUnipotent.Cartans.RealFrameDLift
import CombUnipotent.Cartans.RealFrameGeometry

/-! # Stabilizer and sign comparison at an independent physical representative -/

noncomputable section

namespace BMSZ.Counting.CartanD.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Cartans Orbit Symbols Continuation

variable {xs : DualPart} {p q : ℕ} {K : Type} [Group K]
  (D : K ≃* integralPair xs .D) (e : OrdersD xs p q)

variable (z : (orbitTable D e).C)

abbrev selected := (enumerate D e z).2.out.out

variable (u : crossD xs)
  (h : u.val • point (selected D e z) =
    onPoints (e z.1.1) (chamber (e z.1.1)) (physicalPoint D e z.1 z.2))

include h in
theorem match_stabilizer (k : crossD xs) :
    k ∈ Physical (selected D e z) ↔
    u * k * u⁻¹ ∈ Restriction.little z.2 := by
  refine Iff.trans ?_ (physical_stabilizer D e z.1 z.2 (u*k*u⁻¹)).symm
  let E := onPoints (e z.1.1) (chamber (e z.1.1))
  rw [← E.injective.eq_iff, onPoints_action, ← h]
  change k.val • point (selected D e z) = point (selected D e z) ↔
    (u.val * k.val * u.val⁻¹) • (u.val • point (selected D e z)) = _
  rw [mul_smul,inv_smul_smul,mul_smul,(MulAction.injective u.val).eq_iff]

def stabilizers (h : u.val • point (selected D e z) =
    onPoints (e z.1.1) (chamber (e z.1.1)) (physicalPoint D e z.1 z.2)) :
    Physical (selected D e z) ≃ Restriction.little z.2 :=
  Equiv.subtypeEquiv (MulAut.conj u).toEquiv (match_stabilizer D e z u h)

def comparison (h : u.val • point (selected D e z) =
    onPoints (e z.1.1) (chamber (e z.1.1)) (physicalPoint D e z.1 z.2)) :
    InducingChange (MulEquiv.refl (crossD xs))
      (onSubgroup (Physical (selected D e z)) (imaginary (selected D e z)))
      (onSubgroup ((orbitTable D e).stab z) ((orbitTable D e).sign z)) where
  base := u⁻¹
  small := stabilizers D e z u h
  square k := by
    change u⁻¹ * (u * k.val * u⁻¹) = k.val * u⁻¹
    rw [mul_assoc,inv_mul_cancel_left]
  sign k := by
    let w := stabilizers D e z u h k
    exact compare_lift (selected D e z) (rep z.1) z.2.out u h k
      (Restriction.lift z.2 w) (Restriction.lift_eq z.2 w)

end BMSZ.Counting.CartanD.Langlands
