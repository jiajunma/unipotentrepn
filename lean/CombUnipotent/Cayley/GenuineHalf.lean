import CombUnipotent.Cayley.PairedAction

/-! # The two sheets and uniqueness of the genuine square root in (4.7) -/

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

theorem half_sq (x : roots C) : half C x ^ 2 = gradeDet C (first C x).val 1 :=
  (in_roots _ _).mp x.prop

theorem opposite (x : roots C) : half C (deck C*x) = -half C x := by
  rw [map_mul,(genuine C).2,neg_one_mul]

theorem different (x : roots C) : deck C*x ≠ x := by
  intro h
  have hh := opposite x
  rw [h] at hh
  exact char_nonzero _ _ (neg_eq_self.mp hh.symm)

theorem two (x y : roots C) : first C y = first C x ↔ y = x ∨ y = deck C*x := by
  have h := double_standard C 0
  have he (u v : roots C) (h₁ : first C u = first C v) (h₂ : half C u = half C v) :
      u = v := h.ext (congrArg Subtype.val h₁) h₂
  constructor
  · intro k
    have hh : half C y ^ 2 = half C x ^ 2 := by rw [half_sq,half_sq,k]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hh with hp|hp
    · exact Or.inl (he y x k hp)
    exact Or.inr (he y _ (by rw [map_mul,(genuine C).1,one_mul,k]) (hp.trans (opposite x).symm))
  rintro (rfl|rfl)
  · rfl
  rw [map_mul,(genuine C).1,one_mul]

variable (hd : C.d = -1)
include hd

theorem matrix_root (a : C.complexK) : ∃ b : C.complexK, b*b = a := by
  let f := positive C a
  obtain ⟨q,hq,_⟩ := root_fixes (A := f.toLinearMap) f.injective
  let T := Polynomial.aeval f.toLinearMap q
  have hT : Function.Injective T := by
    intro x y he
    exact f.injective (show f.toLinearMap x = f.toLinearMap y by
      rw [← hq,mul_apply_eq_comp,mul_apply_eq_comp,show T x = T y from he])
  obtain ⟨b,hb⟩ := (positive_bijective hd).surjective (LinearEquiv.ofInjectiveEndo T hT)
  refine ⟨b,(positive_bijective hd).injective ?_⟩
  rw [map_mul,hb]
  exact LinearEquiv.ext (LinearMap.congr_fun hq)

theorem equation_4_7 (χ : roots C →* ℂ) (hs : χ (deck C) = -1)
    (h : ∀ i, χ i ^ 2 = gradeDet C (first C i).val 1) : χ = half C := by
  apply MonoidHom.ext
  intro x
  obtain ⟨a,ha⟩ := matrix_root hd (first C x)
  obtain ⟨y,rfl⟩ := onto C a
  have he : first C x = first C (y*y) := by rw [map_mul,ha]
  have hy : χ (y*y) = half C (y*y) := by rw [map_mul,map_mul,← sq,← sq,h,half_sq]
  rcases (two _ _).mp he with hx | hx
  · rw [hx,hy]
  rw [hx,map_mul,hs,hy,opposite,neg_one_mul]

end Lift

end Levi

end BMSZ.Cayley
