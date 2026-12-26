import CombUnipotent.Specht.InduceLabels

/-! # The intermediate subgroup on page 59 and its cosets -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Roots
variable {I J : Type} [Fintype I] [Fintype J]

def joint (I J : Type) [Fintype I] [Fintype J] :
    Subgroup (SignedPerm I × SignedPerm J) :=
  (even (I ⊕ J)).comap blocks

theorem joint_iff (x : SignedPerm I × SignedPerm J) :
    x ∈ joint I J ↔ parity x.1 = parity x.2 := by
  change parity (blocks (x.1,x.2)) = 1 ↔ _
  rw [blocks_parity]
  constructor
  · intro h
    calc
      _ = parity x.1 * (parity x.2 * parity x.2) := by rw [parity_sq,mul_one]
      _ = _ := by rw [← mul_assoc,h,one_mul]
  · intro h
    rw [h,parity_sq]

def bothEven (I J : Type) [Fintype I] [Fintype J] :
    even I × even J →* joint I J where
  toFun p := ⟨(p.1.val,p.2.val),(joint_iff _).mpr
    ((mem_even.mp p.1.prop).trans (mem_even.mp p.2.prop).symm)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem both_injective : Function.Injective (bothEven I J) := by
  intro x y h
  exact Prod.ext (Subtype.ext (congrArg (fun z ↦ z.val.1) h))
    (Subtype.ext (congrArg (fun z ↦ z.val.2) h))

def component (I J : Type) [Fintype I] [Fintype J] : joint I J →* ℂ :=
  parity.comp ((MonoidHom.fst _ _).comp (joint I J).subtype)

theorem component_range (x : joint I J) :
    (∃ u, bothEven I J u = x) ↔ component I J x = 1 := by
  constructor
  · rintro ⟨u,rfl⟩
    exact u.1.prop
  · intro h
    have ht : parity x.val.1 = 1 := h
    have hu : parity x.val.2 = 1 := ((joint_iff _).mp x.prop).symm.trans ht
    exact ⟨(⟨_,ht⟩,⟨_,hu⟩),rfl⟩

variable {a : SignedPerm I} {b : SignedPerm J}

def simultaneous (ha : parity a = -1) (hb : parity b = -1) : joint I J :=
  ⟨(a,b),(joint_iff _).mpr (ha.trans hb.symm)⟩

theorem joint_double (ha : parity a = -1) (hb : parity b = -1) :
    Double (bothEven I J) (component I J) (simultaneous ha hb) :=
  ⟨both_injective,fun x ↦ parity_sq x.val.1,component_range,ha⟩

theorem joint_carry (ha : parity a = -1) (hb : parity b = -1) (x : even I × even J) :
    simultaneous ha hb * bothEven I J (carry a x.1,carry b x.2) =
      bothEven I J x * simultaneous ha hb :=
  Subtype.ext (Prod.ext (carry_mul _ _) (carry_mul _ _))

theorem both_bijective (h : IsEmpty I ∨ IsEmpty J) :
    Function.Bijective (bothEven I J) := by
  refine ⟨both_injective,fun x ↦ (component_range x).mpr ?_⟩
  change parity x.val.1 = 1
  rcases h with hi|hj
  · simp [parity_apply]
  · rw [(joint_iff _).mp x.prop]
    simp [parity_apply]

theorem single_coset {G H V : Type} [Group G] [Group H] [Finite G] [Finite H]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (φ : H →* G) (h : Function.Bijective φ) (ρ : Representation ℂ H V) (x : H) :
    (coind φ ρ).character (φ x) = ρ.character x := by
  let e : Unit × H ≃ G := (Equiv.punitProd H).trans (Equiv.ofBijective φ h)
  rw [character_cosets _ _ (fun _ ↦ 1) e (fun _ _ ↦ (one_mul _).symm),Fintype.sum_unique,
    term_eval _ _ h.1 _ _ x (by simp)]

theorem joint_restrict {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (even I × even J) V) (ha : parity a = -1) (hb : parity b = -1)
    (x : even I × even J) :
    (coind (bothEven I J) ρ).character (bothEven I J x) =
    ρ.character x + ρ.character (carry a x.1,carry b x.2) :=
  (joint_double ha hb).restricted ρ _ _ (joint_carry ha hb x)

end BMSZ.Counting.Wreath
