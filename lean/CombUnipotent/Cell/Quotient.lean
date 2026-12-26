import CombUnipotent.Cell.Parameters

/-! # The symbol calculation in Counting Proposition 8.3 -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

noncomputable section
open DualPart DualPart.Weyl Orbit
open Analysis (Kind)

variable {xs : DualPart} {s : Kind} {γ : RootType}
  (h : DualOrbit xs (root s)) (i : Branch)

def mapClass (h : DualOrbit xs (root s)) (i : Branch) : Abar (good xs s) (root s) → Support xs s i :=
  Quotient.lift (β := Support xs s i) (s := relations (good xs s) (root s))
    (fun w ↦ ⟨parameter h i w,allChains h w,label_eq h i w⟩)
    (fun u v he ↦ Subtype.ext ((parameter_iff h i u v).mpr he))

theorem mapClass_bijective : Function.Bijective (mapClass h i) := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | _ u =>
      induction b using Quotient.inductionOn with
      | _ v =>
        intro he
        apply Quotient.sound
        exact (parameter_iff h i u v).mp (congrArg Subtype.val he)
  · rintro ⟨_,x,rfl⟩
    obtain ⟨w,rfl⟩ := (allChains h).surjective x
    exact ⟨Quotient.mk _ w,Subtype.ext (label_eq h i w).symm⟩

def prop_8_3 (h : DualOrbit xs (root s)) (i : Branch) : Abar (good xs s) (root s) ≃ Support xs s i :=
  Equiv.ofBijective _ (mapClass_bijective h i)

theorem prop_8_3_apply (w : Selected (good xs s) (root s)) :
    (prop_8_3 h i (Quotient.mk _ w)).val = parameter h i w := rfl

def trivialSelection (xs : DualPart) (γ : RootType) : Selected xs γ :=
  ⟨∅,mem_powerset.mpr (empty_subset _)⟩

def SpecialStages (x : Stages xs s) :=
  Special (Bad.odd s) (badEnd x.1) ∧ Special (fullGroup (root s)) (goodEnd x.2)

def specialLabel (h : DualOrbit xs (root s)) (i : Branch) :=
  parameter h i (trivialSelection _ _)

theorem special_exact (x : Stages xs s) :
    SpecialStages x ↔ labelOf i x = specialLabel h i := by
  obtain ⟨w,rfl⟩ := (allChains h).surjective x
  obtain ⟨hb,hg⟩ := Prod.mk.inj (allChains_end h w)
  rw [SpecialStages,hb,hg,and_iff_right (show Special (Bad.odd s) (Bad.shapes (badDiagram h)) from
    Or.inl (bad_special h.gl_sorted (Bad.valid_gl h))),label_eq,specialLabel]
  simp only [parameter,encode,Prod.mk.injEq,true_and,tag_eq]
  exact unique_special h.good w

def IsSpecial (l : Labels) (xs : DualPart) (s : Kind) (i : Branch) :=
  ∃ x : Stages xs s, labelOf i x = l ∧ SpecialStages x

include h in
theorem unique_special_label :
    ∃! v : Support xs s i, IsSpecial v.val xs s i := by
  let w := trivialSelection (good xs s) (root s)
  refine ⟨prop_8_3 h i (Quotient.mk _ w),⟨allChains h w,label_eq h i w,
    (special_exact h i _).mpr (label_eq h i w)⟩,?_⟩
  rintro v ⟨x,hx,hsp⟩
  exact Subtype.ext (hx.symm.trans ((special_exact h i x).mp hsp))

end

end BMSZ.Counting.Symbols
