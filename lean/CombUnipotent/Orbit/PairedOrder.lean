import CombUnipotent.Orbit.OrientationFrame

/-! # Comparing the two orders in (6.5) and (6.7) -/

noncomputable section

namespace BMSZ.Orbit.Orientation
open Module ClassicalSpace
open scoped ComplexConjugate

variable {V Z : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
  {C : ClassicalSpace V} {k : ℕ}

abbrev Slot (k : ℕ) := (Fin k ⊕ Fin k) × Bool

def partner (p : Slot k) : Slot k := (p.1.swap,!p.2)

/-- Place the pairs of the second block in reverse order. The
positions within a pair always have the order false, true. -/
def position : Slot k → Fin (2*(2*k))
  | (.inl i,b) => ⟨2*i.val + b.toNat, by cases b <;> simp <;> omega⟩
  | (.inr i,b) => ⟨2*(2*k-1-i.val) + b.toNat, by cases b <;> simp <;> omega⟩

theorem position_bijective : Function.Bijective (position (k := k)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨i|i,b⟩ ⟨j|j,c⟩ h <;> cases b <;> cases c <;>
      simp [position,Fin.ext_iff] at h ⊢ <;> omega
  · simp [Slot]; omega

def order (k : ℕ) : Slot k ≃ Fin (2*(2*k)) := Equiv.ofBijective position position_bijective

theorem order_partner (s : Slot k) : order k (partner s) = (order k s).rev := by
  change position (partner s) = (position s).rev
  rcases s with ⟨i|i,b⟩ <;> cases b <;>
    simp [partner,position,Fin.ext_iff,Fin.val_rev] <;> omega

/-- The 4k vectors x,Jx and Lx,-LJx, with the latter pairs
in reverse order. -/
def flag (C : ClassicalSpace V) (x : Fin k → V) : Slot k → V
  | (.inl i,false) => x i
  | (.inl i,true) => C.J (x i)
  | (.inr i,false) => C.L (x i)
  | (.inr i,true) => -C.L (C.J (x i))

def roots (C : ClassicalSpace V) (x : Fin k → V) : Fin k ⊕ Fin k → V :=
  Sum.elim x (fun i ↦ C.L (x i))

def quaternionicList (C : ClassicalSpace V) (u : Fin k ⊕ Fin k → V) : Slot k → V
  | (i,false) => Complex.I • u i
  | (i,true) => C.J (u i)

def multiplier : Slot k → ℂ
  | (_,false) => Complex.I
  | (.inl _,true) => 1
  | (.inr _,true) => -1

theorem change (C : ClassicalSpace V) (x : Fin k → V) (p : Slot k) :
    quaternionicList C (roots C x) p = multiplier p • flag C x p := by
  rcases p with ⟨i|i,b⟩ <;> cases b <;> simp [quaternionicList,roots,flag,multiplier,C.comm]

theorem product (k : ℕ) : ∏ i : Slot k, multiplier i = 1 := by
  rw [Fintype.prod_prod_type,Fintype.prod_sum_type]
  simp [multiplier,← mul_pow,Complex.I_mul_I]

/-- Equality in every alternating realization of the top exterior
power. This also checks the sign, which is lost on squaring. -/
theorem wedge_eq (C : ClassicalSpace V) (x : Fin k → V)
    (F : V [⋀^Fin (2*(2*k))]→ₗ[ℂ] Z) :
    F (quaternionicList C (roots C x) ∘ (order k).symm) = F (flag C x ∘ (order k).symm) := by
  have h := F.map_smul_univ (fun i ↦ multiplier ((order k).symm i)) (flag C x ∘ (order k).symm)
  rw [(order k).symm.prod_comp,product,one_smul] at h
  simpa only [Function.comp_def,change] using h

end BMSZ.Orbit.Orientation
