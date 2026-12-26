import CombUnipotent.Specht.JointParity

/-! # Comparison of induction to the joint parity group with a full lift on the first factor -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Paired
variable {I J V W U Z : Type} [Fintype I] [Fintype J]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]
  (A : Representation ℂ (even I) V) (B : Representation ℂ (SignedPerm J) W)
  (C : Representation ℂ (even I) U) (D : Representation ℂ (even J) Z)

abbrev down {K T : Type} [Fintype K] [AddCommGroup T] [Module ℂ T]
    (σ : Representation ℂ (SignedPerm K) T) : Representation ℂ (even K) T :=
  σ.comp (even K).subtype

theorem joint_regular [Nonempty J] (x : even I × even J) :
    (coind (bothEven I J) (outer A (down B))).character (bothEven I J x) =
    (coind (even I).subtype A).character x.1.val * B.character x.2.val := by
  obtain ⟨r,s⟩ := x
  cases isEmpty_or_nonempty I with
  | inl h =>
    rw [single_coset _ (both_bijective (Or.inl h)),char_outer,coind_empty]
    rfl
  | inr h =>
    obtain ⟨a,ha⟩ := (signed_cut I).odd
    obtain ⟨b,hb⟩ := (signed_cut J).odd
    rw [joint_restrict _ ha hb,char_outer,char_outer]
    change A.character r * B.character s.val +
      A.character (carry a r) * B.character (carry b s).val =
        (coind (even I).subtype A).character ((even I).subtype r) * _
    rw [carry_trace,← add_mul,(odd_double ha).restricted _ r (carry a r) (carry_mul _ _)]

theorem joint_trace [Nonempty J] (x : joint I J) :
    (coind (bothEven I J) (outer A (down B))).character x =
      (coind (even I).subtype A).character x.val.1 * B.character x.val.2 := by
  by_cases h : component I J x = 1
  · obtain ⟨u,rfl⟩ := (component_range x).mpr h
    exact joint_regular A B u
  · have ht : parity x.val.1 = -1 :=
      (mul_self_eq_one_iff.mp (parity_sq x.val.1)).resolve_left h
    have hu := ((joint_iff _).mp x.prop).symm.trans ht
    rw [(joint_double ht hu).vanishes _ _ h,(odd_double ht).vanishes A x.val.1 h,zero_mul]

theorem joint_character [Nonempty J] :
    (coind (bothEven I J) (outer A (down B))).character =
    character (V := ↥(coindV (even I).subtype A) ⊗[ℂ] W) ((outer (coind (even I).subtype A) B).comp (joint I J).subtype) := by
  funext g
  rw [joint_trace]
  exact (char_outer (coind (even I).subtype A) B g.val.1 g.val.2).symm

/-- The first equality on p. 59 with the intermediate induction. -/
def mixed :=
  finrank ℂ (IntertwiningMap (outer A (down B))
    ((ind (bothEven I J) (outer C D)).comp (bothEven I J)))

theorem mixed_product [Nonempty J] :
    mixed A B C D =
    finrank ℂ (C.IntertwiningMap (down (coind (even I).subtype A))) *
    finrank ℂ (D.IntertwiningMap (down B)) := by
  rw [mixed,← coind_hom,hom_symm,ind_coind,coind_hom]
  rw [← outer_hom]
  refine hom_same_char (U := ↥(coindV (even I).subtype A) ⊗[ℂ] W) _ _ _ ?_
  funext x
  obtain ⟨g,h⟩ := x
  rw [char_outer]
  exact joint_regular A B (g,h)

theorem mixed_pure [IsEmpty J] :
    mixed A B C D =
    finrank ℂ (C.IntertwiningMap A) * finrank ℂ (D.IntertwiningMap (down B)) := by
  rw [mixed,← coind_hom,hom_symm,ind_coind,coind_hom]
  rw [← outer_hom]
  apply hom_same_char
  exact funext (single_coset _ (both_bijective (Or.inr inferInstance)) _)

end BMSZ.Counting.Wreath
