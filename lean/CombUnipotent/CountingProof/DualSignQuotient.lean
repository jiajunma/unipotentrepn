import CombUnipotent.CountingProof.DualLinear
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center

/-! # The central scalar quotient in the unitary cover row

All other rows have trivial sign subgroup. In the cover row a
group element is represented by a general linear transformation
up to one common scalar sign. This also covers dimension zero,
where the two scalar transformations coincide.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots

variable {n : ℕ} {f : Family}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def signs (D : Model n f V) : Subgroup (linearGroup D) where
  carrier := {g | g = 1 ∨ (f = .cover ∧ ∀ x, g.val x = -x)}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro g k (rfl | ⟨h, hg⟩) hk
    · rwa [one_mul]
    rcases hk with rfl | ⟨_, hk⟩
    · rw [mul_one]
      exact Or.inr ⟨h, hg⟩
    · left
      apply Subtype.ext
      apply LinearEquiv.ext
      intro x
      change g.val (k.val x) = x
      rw [hk, hg, neg_neg]
  inv_mem' := by
    rintro g (rfl | ⟨h, hg⟩)
    · exact Or.inl inv_one
    right
    refine ⟨h, fun x ↦ ?_⟩
    change g.val.symm x = -x
    apply g.val.injective
    rw [LinearEquiv.apply_symm_apply, hg, neg_neg]

theorem signs_center (D : Model n f V) : signs D ≤ Subgroup.center (linearGroup D) := by
  rintro z (rfl | ⟨_, hz⟩)
  · exact Subgroup.one_mem _
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change g.val (z.val x) = z.val (g.val x)
  rw [hz, hz, map_neg]

instance signs_normal (D : Model n f V) : (signs D).Normal :=
  Subgroup.normal_of_le_center (signs_center D)

theorem signs_trivial (D : Model n f V) (hf : f ≠ .cover) : signs D = ⊥ := by
  apply bot_unique
  intro g hg
  exact Subgroup.mem_bot.mpr (hg.resolve_right (fun h ↦ hf h.1))

abbrev group (D : Model n f V) := linearGroup D ⧸ signs D

def quotient (D : Model n f V) : linearGroup D →* group D :=
  QuotientGroup.mk' (signs D)

theorem quotient_onto (D : Model n f V) : Function.Surjective (quotient D) :=
  QuotientGroup.mk'_surjective _

theorem quotient_eq_iff {D : Model n f V} (g k : linearGroup D) :
    quotient D g = quotient D k ↔
      g = k ∨ (f = .cover ∧ ∀ x, g.val x = -(k.val x)) := by
  change (g : linearGroup D ⧸ signs D) = k ↔ _
  rw [QuotientGroup.eq_iff_div_mem]
  change (g / k = 1 ∨ (f = .cover ∧ ∀ x, (g / k).val x = -x)) ↔ _
  rw [div_eq_one]
  apply or_congr Iff.rfl
  apply and_congr_right
  intro _
  change (∀ x, g.val (k.val.symm x) = -x) ↔ _
  constructor
  · intro h x
    simpa only [LinearEquiv.symm_apply_apply] using h (k.val x)
  · intro h x
    rw [h, LinearEquiv.apply_symm_apply]

theorem quotient_bijective (D : Model n f V) (hf : f ≠ .cover) :
    Function.Bijective (quotient D) :=
  ⟨fun g k h ↦ ((quotient_eq_iff g k).mp h).resolve_right fun he ↦ hf he.1,
    quotient_onto D⟩

end BMSZ.Counting.DualGroup
