import CombUnipotent.AC.PositiveGrading
import CombUnipotent.AC.SpecialFibre

/-! # Reduction of the colon ideals and detection of a homogeneous subideal -/

noncomputable section
namespace BMSZ.AC.Saturation
open Module

variable {B : Type} [Ring B] {z : Parameter B}

variable {A : Type} [CommRing A] (p : SpecialFibre z A)

namespace SpecialFibre

/-- The image of the left ideal (L : t^k) in the commutative quotient. -/
def colonImage (L : Ideal B) (k : ℕ) : Ideal A where
  carrier := {a | ∃ x : B, z.t^k*x ∈ L ∧ p.reduce x = a}
  zero_mem' := ⟨0,by rw [mul_zero]; exact L.zero_mem,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,by rw [mul_add]; exact L.add_mem hx hy,map_add _ _ _⟩
  smul_mem' := by
    rintro a _ ⟨x,hx,rfl⟩
    obtain ⟨b,rfl⟩ := p.onto a
    refine ⟨b*x,?_,map_mul _ _ _⟩
    rw [← mul_assoc,((z.central b).pow_left k).eq,mul_assoc]
    exact L.mul_mem_left _ hx

theorem colon_mono : Monotone p.colonImage := by
  rintro L M h k _ ⟨x,hx,rfl⟩
  exact ⟨x,h hx,rfl⟩

theorem colon_step (L : Ideal B) : Monotone (p.colonImage L) := by
  apply monotone_nat_of_le_succ
  rintro k _ ⟨x,hx,rfl⟩
  refine ⟨x,?_,rfl⟩
  rw [pow_succ',mul_assoc]
  exact L.mul_mem_left _ hx

end SpecialFibre

namespace Pieces
variable (D : Pieces z) {L M : Ideal B}

/-- Match the reductions at the current exponent, then reduce the degree
and increase the exponent. Only the smaller ideal must be homogeneous. -/
theorem colon_parts (h : L ≤ M) (hl : D.Homogeneous L)
    (he : ∀ k, p.colonImage L k = p.colonImage M k)
    (d k : ℕ) (x : B) (hx : z.t^k*x ∈ M) : z.t^k * D.part d x ∈ L := by
  induction d using Nat.strong_induction_on generalizing k x with
  | ind d ih =>
    have hr : p.reduce x ∈ p.colonImage L k := by
      rw [he]
      exact ⟨x,hx,rfl⟩
    obtain ⟨y,hy,ey⟩ := hr
    have hz : x-y ∈ z.power 1 := (p.kernel _).mpr (by rw [map_sub,ey,sub_self])
    obtain ⟨u,hu⟩ := hz
    rw [pow_one] at hu
    have hxy : x = y+z.t*u := by rw [hu,add_comm,sub_add_cancel]
    rw [hxy,map_add,mul_add]
    apply L.add_mem
    · rw [← D.shift_pow]
      exact hl _ _ hy
    cases d with
    | zero => rw [D.vanish,mul_zero]; exact L.zero_mem
    | succ d =>
      rw [D.shift,← mul_assoc,← pow_succ]
      apply ih d (Nat.lt_succ_self d)
      rw [pow_succ,mul_assoc,hu,mul_sub]
      exact M.sub_mem hx (h hy)

theorem of_colons (h : L ≤ M) (hl : D.Homogeneous L)
    (he : ∀ k, p.colonImage L k = p.colonImage M k) : L = M := by
  refine le_antisymm h fun x hx ↦ ?_
  obtain ⟨n,e⟩ := D.split x
  rw [← e]
  refine L.sum_mem fun i _ ↦ ?_
  simpa only [pow_zero,one_mul] using
    D.colon_parts p h hl he i 0 x (by simpa only [pow_zero,one_mul] using hx)

end Pieces

end BMSZ.AC.Saturation
