import CombUnipotent.CountingProof.ChamberChoice

/-! # The weight stabilizer lies in the integral subgroup and factors over the two blocks -/

noncomputable section

namespace BMSZ.Counting.Roots
open Equiv SignedPerm
open scoped Classical
variable {I J : Type}

open Dynkin Paired Sum

variable {x : I → ℤ} {y : J → ℤ} {p q : ℕ}

theorem fixed_lattice (x : I → ℤ) : stabilizer x ≤ lattice x := by
  intro g hg
  exact (mem_lattice x g).mpr ⟨fun _ ↦ 0,fun i ↦ by simpa using (show Fixes x g from hg) i⟩

theorem fixes_blocks (g : SignedPerm I) (h : SignedPerm J) :
    blocks (g,h) ∈ stabilizer (Sum.elim x y) ↔ g ∈ stabilizer x ∧ h ∈ stabilizer y := by
  constructor
  · exact fun hw ↦ ⟨fun i ↦ hw (inl i),fun j ↦ hw (inr j)⟩
  · rintro ⟨hg,hh⟩
    exact Sends.blocks (x := x) (y := y) (x' := x) (y' := y) (g := g) (k := h) hg hh

variable [Fintype I] [Fintype J]

def weightStab (t : Dynkin) (x : I → ℤ) := weyl I t ⊓ stabilizer x

theorem odd_even (hx : Coset p x) (hp : p ≠ 0) : stabilizer x ≤ even I :=
  stabilizer_even fun i ↦ by have := hx i; omega

theorem effective_stab (t : Dynkin) (hx : Coset p x) :
    weightStab (effective t p) x = weightStab t x := by
  unfold effective
  split
  · next h =>
    obtain ⟨rfl,hp⟩ := h
    rw [weightStab,weightStab,weyl,weyl,top_inf_eq,inf_eq_right]
    exact odd_even hx (by omega)
  rfl

theorem weight_split (t : Dynkin) (hx : Coset p x) (hy : Coset q y) (hne : p ≠ q) :
    weightStab t (Sum.elim x y) =
      ((weightStab (effective t p) x).prod (weightStab (effective t q) y)).map blocks := by
  rw [effective_stab _ hx,effective_stab _ hy]
  apply le_antisymm
  · intro w hw
    obtain ⟨g,h,rfl⟩ := decompose hx hy hne (fixed_lattice _ hw.2)
    obtain ⟨hg,hh⟩ := (fixes_blocks _ _).mp hw.2
    refine ⟨(g,h),⟨⟨?_,hg⟩,⟨?_,hh⟩⟩,rfl⟩
    · cases t with
      | A => exact ((block_weyl _ _ A).mp hw.1).1
      | D =>
        by_cases he : p = 0
        · exact (parity_D hw.1).trans (odd_even hy (by omega) hh)
        · exact odd_even hx he hg
      | _ => exact Subgroup.mem_top _
    · cases t with
      | A => exact ((block_weyl _ _ A).mp hw.1).2
      | D =>
        by_cases he : q = 0
        · exact (parity_D hw.1).symm.trans (odd_even hx (by omega) hg)
        · exact odd_even hy he hh
      | _ => exact Subgroup.mem_top _
  · rintro _ ⟨⟨g,h⟩,hh,rfl⟩
    refine ⟨(block_weyl _ _ _).mpr ?_,(fixes_blocks _ _).mpr ⟨hh.1.2,hh.2.2⟩⟩
    have h₁ : g ∈ weyl _ t := hh.1.1
    have h₂ : h ∈ weyl _ t := hh.2.1
    cases t with
    | A => exact ⟨h₁,h₂⟩
    | D => simp [mem_even.mp h₁,mem_even.mp h₂]
    | _ => exact True.intro

theorem weight_integral [DecidableEq I] [DecidableEq J] (t : Dynkin)
    (hx : Coset p x) (hy : Coset q y) (hne : p ≠ q) :
    weightStab t (Sum.elim x y) ≤ integralW t (Sum.elim x y) := by
  rw [weight_split t hx hy hne,integral_product t hx hy hne]
  rintro _ ⟨⟨g,h⟩,hh,rfl⟩
  exact blocks_mem.mpr ⟨hh.1.1,hh.2.1⟩

def weightEquiv (t : Dynkin) (hx : Coset p x) (hy : Coset q y) (hne : p ≠ q) :
    weightStab t (Sum.elim x y) ≃* weightStab (effective t p) x × weightStab (effective t q) y :=
  (MulEquiv.subgroupCongr (weight_split t hx hy hne)).trans
    ((Subgroup.equivMapOfInjective _ blocks blocks_injective).symm.trans
      (Subgroup.prodEquiv _ _))

end BMSZ.Counting.Roots
