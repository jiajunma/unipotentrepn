import CombUnipotent.Cartans.OrbitMatch

/-! # Splitting the image of an intertwiner over a finite group -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H I J V W : Type} [Group G] [Group H] [Group I] [Group J]
  [Finite G] [Finite H] [Finite I] [Finite J]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

variable {A : Representation ℂ G V} {B : Representation ℂ G W}

abbrev kernel (f : A.IntertwiningMap B) := (IntertwiningMap.ker A B f).toRepresentation

def inclusion (f : A.IntertwiningMap B) : (kernel f).IntertwiningMap A where
  toLinearMap := f.toLinearMap.ker.subtype
  isIntertwining' _ := rfl

omit [Finite G] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem incl_injective (f : A.IntertwiningMap B) : Function.Injective (inclusion f) :=
  Subtype.val_injective

omit [Finite G] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem incl_zero (f : A.IntertwiningMap B) (x) : f (inclusion f x) = 0 := x.property

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- The inverse on the image can be chosen equivariantly. -/
theorem inner_inverse (f : A.IntertwiningMap B) :
    ∃ s : B.IntertwiningMap A, ∀ x, f (s (f x)) = f x := by
  obtain ⟨r,hr⟩ := retract (inclusion f) (incl_injective f)
  let u := f.comp (inclusion r)
  have hu : Function.Injective u := by
    refine (injective_iff_map_eq_zero u).mpr ?_
    intro x hx
    let t : (IntertwiningMap.ker A B f).toSubmodule := ⟨inclusion r x,hx⟩
    have ht := hr t
    change r (inclusion r x) = t at ht
    rw [incl_zero] at ht
    apply incl_injective r
    exact (congrArg (inclusion f) ht.symm).trans (by simp)
  obtain ⟨v,hv⟩ := retract u hu
  refine ⟨(inclusion r).comp v,fun x ↦ ?_⟩
  let t : (IntertwiningMap.ker A (kernel f) r).toSubmodule :=
    ⟨x - inclusion f (r x), by
      change r (x - inclusion f (r x)) = 0
      rw [map_sub,hr,sub_self]⟩
  have ht : u t = f x := by
    change f (x - inclusion f (r x)) = f x
    rw [map_sub,incl_zero,sub_zero]
  change u (v (f x)) = f x
  rw [← ht,hv]

end BMSZ.Counting.CrossAction
