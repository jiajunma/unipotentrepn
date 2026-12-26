import CombUnipotent.CountingProof.LatticeWeyl

/-! # Exact indices at both inclusions in (6.22), including the exceptions in Proposition 6.13 -/

noncomputable section

namespace BMSZ.Counting.Roots
open Equiv SignedPerm
open scoped Classical
variable {I J : Type}

open Dynkin Sum

variable [Fintype I] [Fintype J] {p q : ℕ} {x : I → ℤ} {y : J → ℤ}

theorem trivial_parity [IsEmpty I] (g : SignedPerm I) : parity g = 1 := by simp [parity_apply]

theorem index_C (hx : Coset p x) (hy : Coset q y) (hne : p ≠ q) :
    (product I J D C).relIndex (fullCoset C (Sum.elim x y)) =
      if Nonempty I then 2 else 1 := by
  split
  · next h =>
    obtain ⟨i⟩ := h
    apply Subgroup.relIndex_eq_two_iff.mpr
    refine ⟨blocks (SignedPerm.flip i,1),⟨Subgroup.mem_top _,lattice_blocks hx hy _ _⟩,?_⟩
    intro w hw
    obtain ⟨g,k,rfl⟩ := decompose hx hy hne hw.2
    rw [← map_mul,Prod.mk_mul_mk,blocks_mem,blocks_mem]
    rcases mul_self_eq_one_iff.mp (parity_sq g) with h|h <;>
      norm_num [weyl,mem_even,h,Xor]
  · next h =>
    let := not_nonempty_iff.mp h
    apply Subgroup.relIndex_eq_one.mpr
    intro w hw
    obtain ⟨g,k,rfl⟩ := decompose hx hy hne hw.2
    exact blocks_mem.mpr ⟨trivial_parity g,Subgroup.mem_top _⟩

theorem parity_D {g : SignedPerm I} {h : SignedPerm J}
    (hm : blocks (g,h) ∈ weyl (I ⊕ J) D) : parity g = parity h := by
  have e : parity g * parity h = 1 := (block_weyl g h D).mp hm
  calc parity g
    _ = parity g * (parity h * parity h) := by simp
    _ = parity h := by rw [← mul_assoc,e,one_mul]

theorem index_D (hx : Coset p x) (hy : Coset q y) (hne : p ≠ q) :
    (product I J D D).relIndex (fullCoset D (Sum.elim x y)) =
      if Nonempty I ∧ Nonempty J then 2 else 1 := by
  split
  · next h =>
    obtain ⟨⟨i⟩,⟨j⟩⟩ := h
    apply Subgroup.relIndex_eq_two_iff.mpr
    refine ⟨blocks (SignedPerm.flip i,SignedPerm.flip j),
      ⟨by simp [weyl,mem_even,blocks_parity],lattice_blocks hx hy _ _⟩,?_⟩
    intro w hw
    obtain ⟨g,k,rfl⟩ := decompose hx hy hne hw.2
    rw [← map_mul,Prod.mk_mul_mk,blocks_mem,blocks_mem]
    rcases mul_self_eq_one_iff.mp (parity_sq g) with h|h <;>
      norm_num [weyl,mem_even,← parity_D hw.1,h,Xor]
  · next h =>
    apply Subgroup.relIndex_eq_one.mpr
    intro w hw
    obtain ⟨g,k,rfl⟩ := decompose hx hy hne hw.2
    have he := parity_D hw.1
    apply blocks_mem.mpr
    rw [weyl,weyl,mem_even,mem_even,he,and_self]
    rcases not_and_or.mp h with h|h
    · let := not_nonempty_iff.mp h
      exact he.symm.trans (trivial_parity g)
    · let := not_nonempty_iff.mp h
      exact trivial_parity k

/-- Includes the same Weyl group indices for the split and non-split
orthogonal forms. The real representation parameters are a separate issue. -/
theorem prop_6_13_index (f : Family) (hx : Coset p x) (hy : Coset q y) (hne : p ≠ q) :
    (product I J (badType f) (ambient f)).relIndex (fullCoset (ambient f) (Sum.elim x y)) =
      if badType f = D ∧ Nonempty I ∧ (ambient f = C ∨ Nonempty J) then 2 else 1 := by
  have he (t : Dynkin) (ht : t ≠ D) :
      (product I J t t).relIndex (fullCoset t (Sum.elim x y)) = 1 := by
    apply Subgroup.relIndex_eq_one.mpr
    intro w hw
    obtain ⟨g,k,rfl⟩ := decompose hx hy hne hw.2
    apply blocks_mem.mpr
    cases t with
    | A => exact (block_weyl _ _ _).mp hw.1
    | D => contradiction
    | _ => exact ⟨Subgroup.mem_top _,Subgroup.mem_top _⟩
  cases f with
  | classical s =>
    cases s <;> simp [badType,ambient,index_C hx hy hne,index_D hx hy hne,
      he B (by decide),he C (by decide)]
  | _ => simpa [badType,ambient] using he A (by decide)

/-- The metaplectic good block has a further factor two exactly in positive rank. -/
theorem metaplectic_index :
    (product I J C D).relIndex (product I J C C) = if Nonempty J then 2 else 1 := by
  split
  · next h =>
    obtain ⟨j⟩ := h
    apply Subgroup.relIndex_eq_two_iff.mpr
    refine ⟨blocks (1,SignedPerm.flip j),blocks_mem.mpr
      ⟨Subgroup.mem_top _,Subgroup.mem_top _⟩,?_⟩
    rintro _ ⟨⟨g,k⟩,_,rfl⟩
    rw [← map_mul,Prod.mk_mul_mk,blocks_mem,blocks_mem]
    rcases mul_self_eq_one_iff.mp (parity_sq k) with h|h <;>
      norm_num [weyl,mem_even,h,Xor]
  · next h =>
    let := not_nonempty_iff.mp h
    apply Subgroup.relIndex_eq_one.mpr
    rintro _ ⟨⟨g,k⟩,_,rfl⟩
    exact blocks_mem.mpr ⟨Subgroup.mem_top _,trivial_parity k⟩

end BMSZ.Counting.Roots
