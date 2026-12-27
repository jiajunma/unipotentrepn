import CombUnipotent.Cayley.MarkedOrbits

/-! # The linear cover and the cover by square roots of the positive determinant -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace Levi
open St

open Moment.Mode
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {t : Normal C}
variable [FiniteDimensional ℂ V]
variable {s : Analysis.Kind}
open BMSZ.ClassicalSpace.PolarOrbit BMSZ.Analysis.SectionTen.Moment.Cycle BMSZ.Orbit.MYD
variable {G : Type*} [Group G] {p : PolarOrbit.Cover G C}
  {E : ILS} {η : G →* ℂ} {χ : G → ℂ}
namespace Lift
variable {a b : V ≃ₗ[ℂ] V} {i j : G}

/-- In the second case the kernel contains the element of sign -1.
The first condition asserts that the matrix and the scalar together are faithful. -/
structure Standard (p : Cover G C) (η : G →* ℂ) : Prop where
  faithful : ∀ i, p.rep i = 1 → η i = 1 → i = 1
  sheets : (∀ i, η i = 1) ∨
    ((∀ i, η i ^ 2 = gradeDet C (p.rep i) 1) ∧ ∃ z, p.rep z = 1 ∧ η z = -1)

variable (H : Standard p η)
include H

omit [FiniteDimensional ℂ V] in
theorem Standard.ext (hr : p.rep i = p.rep j) (hu : η i = η j) : i = j := by
  apply mul_inv_eq_one.mp
  exact H.faithful _ (by rw [map_mul,hr,← map_mul,mul_inv_cancel,map_one])
    (by rw [map_mul,hu,← map_mul,mul_inv_cancel,map_one])

omit [FiniteDimensional ℂ V] in
theorem above (ha : a ∈ C.complexK) (i : G)
    (hd : gradeDet C (p.rep i) 1 = gradeDet C a 1) :
    ∃! j, p.rep j = a ∧ η j = η i := by
  obtain ⟨j,rfl⟩ := p.onto _ ha
  have h : ∃ k, p.rep k = p.rep j ∧ η k = η i := by
    rcases H.sheets with h|⟨h,z,hz,hη⟩
    · exact ⟨j,rfl,by rw [h,h]⟩
    have he := (h j).trans (hd.symm.trans (h i).symm)
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ he with hu | hu
    · exact ⟨j,rfl,hu⟩
    exact ⟨z*j,by rw [map_mul,hz,one_mul],by rw [map_mul,hη,hu,neg_mul_neg,one_mul]⟩
  obtain ⟨k,hk,hη⟩ := h
  exact ⟨k,⟨hk,hη⟩,fun l hl ↦ H.ext (hl.1.trans hk.symm) (hl.2.trans hη.symm)⟩

omit H in
theorem projected_det (u : Central t) :
    gradeDet C u.val 1 = gradeDet C (projection t u).val 1 := by
  obtain ⟨l,hl⟩ := t.nilpotent
  have h := Characters.factor_product (polar u) t.minus hl 1 0
  have k := Characters.factor_product (polar (sectionMap t (projection t u))) t.minus hl 1 0
  rw [Characters.factor,pow_one,pow_zero,mul_one] at h k
  rw [h]
  change _ = gradeDet C (sectionMap t (projection t u)).val 1
  rw [k]
  exact Finset.prod_congr rfl fun n _ ↦ by rw [row_factors u n,row_factors u n];rfl

end Lift

end Levi

end BMSZ.Cayley
