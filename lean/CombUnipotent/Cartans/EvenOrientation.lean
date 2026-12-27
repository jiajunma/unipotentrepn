import CombUnipotent.Cartans.EvenTable

/-! # The physical determinant-one cross action and the real lift of each stabilizer -/

noncomputable section

namespace BMSZ.Counting.CartanD
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Cartans Symbols Orbit Continuation Roots
variable {B G T A W X : Type} [Group W] [MulAction W X]

/-- For an actual group action the double cosets distinguish precisely the
subgroup orbits in the original orbit. -/
theorem piece_eq (J : Subgroup W) (x : X) (a b : W) :
    BiOrbit.mk J (MulAction.stabilizer W x) a = BiOrbit.mk J (MulAction.stabilizer W x) b ↔
      ∃ j : J, j.val • (a • x) = b • x := by
  rw [BiOrbit.eq]
  constructor
  · rintro ⟨u,hu,k,hk,rfl⟩
    exact ⟨⟨u,hu⟩,by rw [mul_smul,MulAction.mem_stabilizer_iff.mp hk,mul_smul]⟩
  · rintro ⟨j,hj⟩
    refine ⟨j.val,j.property,(j.val*a)⁻¹*b,?_,(mul_inv_cancel_left _ _).symm⟩
    rw [MulAction.mem_stabilizer_iff,mul_smul,← hj,← mul_smul j.val a,inv_smul_smul]

variable {s r : ℕ} {e : B ⊕ G ≃ Space T A (s+r)} [Fintype T] [Fintype A]

/-- Two frames above one orientation represent the same point precisely
when a determinant-one Cartan normalizer relates them. -/
theorem proper_point (v z : Packet s r e) :
    v.point = z.point ∧ orientation v.raw = orientation z.raw ↔
    ∃ g : proper T A s r, g.val • z = v := by
  rw [Packet.point_eq]
  constructor
  · rintro ⟨⟨w,rfl⟩,h⟩
    exact ⟨⟨w,(z.orientation_change w).mp h⟩,rfl⟩
  · rintro ⟨g,rfl⟩
    exact ⟨⟨_,rfl⟩,(z.orientation_change _).mpr g.property⟩

variable [Fintype B] [Fintype G]

theorem proper_action (v : Packet s r e) (u : Cross B G) :
    orientation (u • v).raw = orientation v.raw ↔ u ∈ Wreath.joint B G := by
  change orientation (u • v.raw) = orientation v.raw ↔ parity (blocks u) = 1
  rw [orientation_cross,blocks_parity]
  exact mul_eq_left₀ (IsUnit.ne_zero ((Group.isUnit v.chart).map parity))

theorem joint_conjugate (x y : Cross B G) :
    x⁻¹ * y * x ∈ Wreath.joint B G ↔ y ∈ Wreath.joint B G := by
  change parity (blocks (x⁻¹ * y * x)) = 1 ↔ parity (blocks y) = 1
  rw [map_mul blocks,map_mul blocks,map_inv blocks,map_mul,map_mul,Wreath.parity_inv,
    mul_comm (parity (blocks x)),mul_assoc,parity_sq,mul_one]

variable {H : Type} [Group H] {xs : DualPart} {p q : ℕ}
  (D : H ≃* integralPair xs .D) (o : OrdersD xs p q)
  (z : All o) (a : Restriction.Piece (enlarged D o) (crossD xs) z)

def physicalPoint : Point z.1.s z.1.r (o z.1) :=
  (show Cross _ _ from a.out) • (rep z).point

theorem physical_stabilizer (u : crossD xs) :
    u ∈ Restriction.little a ↔ u.val • physicalPoint D o z a = physicalPoint D o z a := by
  let x : Cross (AxisB xs .D) (AxisG xs .D) := a.out
  change x⁻¹ * u.val * x⁻¹⁻¹ ∈ (rep z).Stab ↔
    u.val • (x • (rep z).point) = x • (rep z).point
  rw [inv_inv,MulAction.mem_stabilizer_iff,mul_smul,mul_smul,inv_smul_eq_iff]

theorem physical_lift (u : Restriction.little a) :
    (rep z).conjugate (Restriction.lift a u) ∈ proper _ _ _ _ := by
  apply ((rep z).proper_conjugate _).mpr
  let x : Cross (AxisB xs .D) (AxisG xs .D) := a.out
  let y : crossD xs := u.val
  change parity (x⁻¹ * y.val * x⁻¹⁻¹).1 * parity (x⁻¹ * y.val * x⁻¹⁻¹).2 = 1
  rw [inv_inv,← blocks_parity]
  exact (joint_conjugate x y.val).mpr y.property

end BMSZ.Counting.CartanD
