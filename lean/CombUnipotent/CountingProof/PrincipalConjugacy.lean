import CombUnipotent.CountingProof.DualClassical
import CombUnipotent.CountingProof.DualRows
import CombUnipotent.CountingProof.DualAdjoint
import CombUnipotent.Orbit.OrthogonalOrbits

/-! # Conjugacy in the actual dual group

The designated partition in nonzero orthogonal dimension has an
odd row. Use it to correct the determinant of an intertwiner.
The linear action on the Lie algebra descends through the scalar
quotient.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Model n f V} {xs : DualPart}

variable {X Y Z : lie D}

theorem conjugate_iff_intertwiner (X Y : lie D) : Conjugate X Y ↔
    ∃ g ∈ linearGroup D, ∀ x, Y.val (g x) = g (X.val x) := by
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨k, rfl⟩ := quotient_onto D g
    exact ⟨k.val, k.property, inner_apply k X⟩
  rintro ⟨g, hg, h⟩
  let k : linearGroup D := ⟨g, hg⟩
  refine ⟨quotient D k, ?_⟩
  rw [adjoint_quotient]
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := k.val.surjective v
  exact (inner_apply k X x).trans (h x).symm

theorem Conjugate.trans (h : Conjugate X Y) (k : Conjugate Y Z) : Conjugate X Z := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := k
  exact ⟨b*a, by rw [map_mul]; rfl⟩

theorem Conjugate.symm (h : Conjugate X Y) : Conjugate Y X := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨g⁻¹, by rw [map_inv]; exact Equiv.symm_apply_apply _ _⟩

theorem classical_conjugate_iff {C : ClassicalSpace V} (h : ClassicalMatch D C) :
    Conjugate X Y ↔ SpecialOrbit C X.val Y.val := by
  rw [conjugate_iff_intertwiner]
  constructor
  · rintro ⟨g, hg, he⟩
    obtain ⟨hi, hd⟩ := (classical_group_iff h g).mp hg
    exact ⟨g, hi, hd, he⟩
  rintro ⟨g, hi, hd, he⟩
  exact ⟨g, (classical_group_iff h g).mpr ⟨hi, hd⟩, he⟩

theorem principal_odd (ho : formKind f = .orthogonal) (hd : dimension n f ≠ 0) :
    ¬EvenRows (diagram (principalRows n f) (principal_sorted n f)).transpose.colLens := by
  intro he
  have a := he 0
  have b := he n
  rw [Neutral.transpose_height, Neutral.transpose_height] at a b
  cases f with
  | classical s =>
    cases s <;> by_cases h : n = 0 <;>
      simp [formKind, dimension, principalRows, h, width, List.countP_cons] at ho hd a b <;>
      (try split_ifs at *) <;> omega
  | _ => cases ho

theorem principal_conjugate (h : Rows X (principalRows n f))
    (k : Rows Y (principalRows n f)) : Conjugate X Y := by
  by_cases hd : dimension n f = 0
  · have : Subsingleton V := Module.finrank_zero_iff.mp (D.size.trans hd)
    exact ⟨1, Subtype.ext (Subsingleton.elim _ _)⟩
  by_cases hl : formKind f = .linear
  · obtain ⟨e, he⟩ := (Jordan.similar_iff h.columns).mpr k.columns
    exact (conjugate_iff_intertwiner X Y).mpr ⟨e, by rw [linearGroup_gl D hl]; trivial, he⟩
  obtain ⟨C, hc⟩ := classical_realization D hl
  apply (classical_conjugate_iff hc).mpr
  have hx := (classical_lie_iff hc X.val).mp X.property
  have hy := (classical_lie_iff hc Y.val).mp Y.property
  by_cases ho : formKind f = .orthogonal
  · exact (special_of_odd hx hy h.columns (principal_odd ho hd)).mpr k.columns
  obtain ⟨g, hg, he⟩ := (nilpotent_isometry rfl hx hy h.columns).mpr k.columns
  exact ⟨g, hg, fun hε ↦ (ho (hc.orthogonal_iff.mp hε)).elim, he⟩

end BMSZ.Counting.DualGroup
