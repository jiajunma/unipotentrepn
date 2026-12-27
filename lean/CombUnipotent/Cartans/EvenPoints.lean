import CombUnipotent.Cartans.EvenFrames

/-! # The full signed frame orbits and their proper subgroup -/

noncomputable section

namespace BMSZ.Counting.CartanD
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

variable {T A B G : Type} {s r : ℕ} {e : B ⊕ G ≃ Space T A (s+r)}

abbrev Point (s r : ℕ) (e : B ⊕ G ≃ Space T A (s+r)) :=
  MulAction.orbitRel.Quotient (Normal T A s r) (Packet s r e)

namespace Packet

def point (v : Packet s r e) : Point s r e := Quotient.mk _ v

theorem point_eq (v z : Packet s r e) : v.point = z.point ↔ ∃ w : Normal T A s r, w • z = v :=
  Quotient.eq

private def move (u : Cross B G) : Point s r e → Point s r e :=
  Quotient.map (u • ·) (by
    rintro v z ⟨w,rfl⟩
    exact ⟨w,(commuting u w z).symm⟩)

instance : MulAction (Cross B G) (Point s r e) where
  smul := move
  one_smul := by rintro ⟨v⟩; exact congrArg point (one_smul (Cross B G) v)
  mul_smul := by rintro x y ⟨v⟩; exact congrArg point (mul_smul x y v)

theorem point_smul (u : Cross B G) (v : Packet s r e) :
    (u • v).point = u • v.point := rfl

theorem same (v z : Packet s r e) :
    (∃ u : Cross B G, u • v.point = z.point) ↔ ∃ w : Normal T A s r, w • v.data = z.data := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨w,hw⟩ := (point_eq z (u • v)).mp hu.symm
    exact ⟨w,congrArg Packet.data hw⟩
  · rintro ⟨w,hw⟩
    obtain ⟨u,hu⟩ := (fiber (w • v) z).mpr hw
    exact ⟨u,((point_eq z (u • v)).mpr ⟨w,(commuting u w v).symm.trans hu⟩).symm⟩

def Returns (v : Packet s r e) (w : Cross B G) (g : Normal T A s r) : Prop :=
  g • v.data = v.data ∧ incl g * v.chart = v.chart * block e w

abbrev Stab (v : Packet s r e) := MulAction.stabilizer (Cross B G) v.point

theorem returns_iff (v : Packet s r e) (u : Cross B G) :
    u ∈ v.Stab ↔ ∃ g, v.Returns u g := by
  rw [MulAction.mem_stabilizer_iff,eq_comm,← point_smul,point_eq]
  apply exists_congr
  intro w
  rw [Packet.ext_iff,ParameterFrame.ext_iff,and_comm,Returns]
  refine and_congr Iff.rfl ?_
  change incl w * (v.chart * (block e u)⁻¹) = v.chart ↔ _
  rw [← mul_assoc,mul_inv_eq_iff_eq_mul]


variable (v : Packet s r e)

private def realLift (x : v.Stab) : Normal T A s r := ((v.returns_iff x.val).mp x.property).choose

private theorem realLift_eq (x : v.Stab) :
    incl (v.realLift x) * v.chart = v.chart * Wreath.block e x.val :=
  ((v.returns_iff x.val).mp x.property).choose_spec.2

/-- The unique real normalizer element ξ w ξ⁻¹ above a fixing element w. -/
def conjugate : v.Stab →* Normal T A s r where
  toFun := v.realLift
  map_one' := by
    apply incl_injective
    apply mul_right_cancel (b := v.chart)
    simpa using v.realLift_eq 1
  map_mul' x y := by
    apply incl_injective
    apply mul_right_cancel (b := v.chart)
    rw [realLift_eq,map_mul,mul_assoc,realLift_eq,← mul_assoc,realLift_eq,mul_assoc,
      Subgroup.coe_mul,map_mul]

theorem conjugate_eq (x : v.Stab) :
    incl (v.conjugate x) = v.chart * Wreath.block e x.val * v.chart⁻¹ :=
  eq_mul_inv_of_mul_eq (v.realLift_eq x)

theorem returns_conjugate (x : v.Stab) : v.Returns x.val (v.conjugate x) :=
  ((v.returns_iff _).mp x.property).choose_spec

theorem unique (w : v.Stab) (g : Normal T A s r) (h : v.Returns w.val g) :
    g = v.conjugate w := by
  apply incl_injective
  rw [v.conjugate_eq]
  exact eq_mul_inv_of_mul_eq h.2



/-- The determinant-one constraint passes through the stabilizer conjugation.
This also holds when the frame has negative orientation. -/
theorem proper_conjugate [Fintype B] [Fintype G] [Fintype T] [Fintype A] (x : v.Stab) :
    v.conjugate x ∈ proper T A s r ↔ parity x.val.1 * parity x.val.2 = 1 := by
  change parity (incl (v.conjugate x)) = 1 ↔ _
  rw [conjugate_eq,map_mul,map_mul,Wreath.parity_inv,mul_comm (parity v.chart),
    mul_assoc,parity_sq,mul_one]
  change parity (rename e (Roots.blocks x.val)) = 1 ↔ _
  rw [parity_rename,Roots.blocks_parity]

end Packet

end BMSZ.Counting.CartanD
