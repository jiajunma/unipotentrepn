import CombUnipotent.CountingProof.SymplecticGroup

/-! # The action on a given symplectic space

Conjugation by a form-preserving coordinate map identifies the image
with the full group on the original space. A different choice changes
the action by an inner automorphism of the covering group.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {s : GroupLabel}

open BMSZ.Counting.Standard

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]

def standardProjection (n : ℕ) : Mp n →* (symplecticSpace n).group :=
  (sympEquiv n).toMonoidHom.comp (project _)

theorem standard_onto (n : ℕ) : Function.Surjective (standardProjection n) :=
  (sympEquiv n).surjective.comp (project_onto _)

def original (e : V (balanced n) ≃ₗ[ℂ] W) : Mp n →* W ≃ₗ[ℂ] W :=
  (autEquiv e).toMonoidHom.comp ((symplecticSpace n).group.subtype.comp (standardProjection n))

theorem original_apply (e : V (balanced n) ≃ₗ[ℂ] W) (x : Mp n) (v : V (balanced n)) :
    original e x (e v) = e ((standardProjection n x).val v) :=
  aut_apply e _ _

theorem original_kernel (e : V (balanced n) ≃ₗ[ℂ] W) (x : Mp n) :
    original e x = 1 ↔ x = 1 ∨ x = centralSign (symp n) := by
  rw [← projection_kernel]
  constructor
  · intro h
    apply (sympEquiv n).injective
    apply Subtype.ext
    apply (autEquiv e).injective
    exact h.trans (map_one (original e)).symm
  · intro h
    change autEquiv e (sympEquiv n (project _ x)).val = _
    rw [h, map_one, Subgroup.coe_one, map_one]

variable [FiniteDimensional ℂ W] {Y : ClassicalData .M W}
  {e f : V (balanced n) ≃ₗ[ℂ] W}

theorem coordinates_preserve (he : (symplecticSpace n).Preserves Y e) :
    BMSZ.ClassicalSpace.Preserves (symplecticSpace n).space Y.space e :=
  ⟨rfl, rfl, he.1, he.2.1⟩

theorem original_range (he : (symplecticSpace n).Preserves Y e) :
    (original e).range = Y.group := by
  have h := coordinates_preserve he
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    let a := standardProjection n x
    have ha : BMSZ.ClassicalSpace.Preserves (symplecticSpace n).space
        (symplecticSpace n).space a.val := ⟨rfl, rfl, a.property.1.1, a.property.1.2⟩
    exact ⟨((h.symm.trans ha).trans h).group, fun k ↦ by cases k⟩
  · intro hg
    have hp : BMSZ.ClassicalSpace.Preserves Y.space Y.space g :=
      ⟨rfl, rfl, hg.1.1, hg.1.2⟩
    have hm : autEquiv e.symm g ∈ (symplecticSpace n).group :=
      ⟨((h.trans hp).trans h.symm).group, fun k ↦ by cases k⟩
    obtain ⟨x, hx⟩ := standard_onto n ⟨_, hm⟩
    refine ⟨x, ?_⟩
    change autEquiv e (standardProjection n x).val = _
    rw [hx]
    exact (autEquiv e).apply_symm_apply g

theorem change_coordinates (he : (symplecticSpace n).Preserves Y e)
    (hf : (symplecticSpace n).Preserves Y f) :
    ∃ u : Mp n, ∀ x, original f (u * x * u⁻¹) = original e x := by
  have ht := (coordinates_preserve he).trans (coordinates_preserve hf).symm
  have hm : e.trans f.symm ∈ (symplecticSpace n).group :=
    ⟨ht.group, fun k ↦ by cases k⟩
  obtain ⟨u, hu⟩ := standard_onto n ⟨_, hm⟩
  refine ⟨u, fun x ↦ ?_⟩
  have h (v : V (balanced n)) : original f u (f v) = e v := by
    rw [original_apply, hu]
    exact f.apply_symm_apply _
  rw [map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul]
  apply LinearEquiv.ext
  intro w
  obtain ⟨v, rfl⟩ := f.surjective w
  change original f u (original f x (f v)) = original e x (original f u (f v))
  rw [original_apply, h, h, original_apply]

end BMSZ.Counting.Metaplectic
