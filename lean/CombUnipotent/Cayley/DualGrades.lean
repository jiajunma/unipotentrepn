import CombUnipotent.Cayley.DeterminantCover

/-! # The two normalized grades and their perfect pairing for L squared equal to minus one -/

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

open PolarOrbit.Graded.Levi
variable (hd : C.d = -1)

abbrev Plus (C : ClassicalSpace V) := C.S.eigenspace 1
abbrev Minus (C : ClassicalSpace V) := C.S.eigenspace (-1)

omit [FiniteDimensional ℂ V] in
theorem plus (x : Plus C) : C.S x.val = x.val :=
  (mem_eigenspace_iff.mp x.prop).trans (one_smul _ _)

omit [FiniteDimensional ℂ V] in
theorem minus (x : Minus C) : C.S x.val = -x.val :=
  (mem_eigenspace_iff.mp x.prop).trans (neg_one_smul _ _)

omit [FiniteDimensional ℂ V] in
theorem decompose (C : ClassicalSpace V) (v : V) :
    ∃ x : Plus C, ∃ y : Minus C, v = x.val + y.val := by
  obtain ⟨x,y,hx,hy,h⟩ := PolarOrbit.Graded.Levi.split C v
  exact ⟨⟨x,mem_eigenspace_iff.mpr (by rw [hx,one_smul])⟩,
    ⟨y,mem_eigenspace_iff.mpr (by rw [hy,neg_one_smul])⟩,h⟩

def sumEquiv (C : ClassicalSpace V) : (Plus C × Minus C) ≃ₗ[ℂ] V :=
  LinearEquiv.ofBijective ((Plus C).subtype.coprod (Minus C).subtype) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      rintro ⟨x,y⟩ h
      change x.val+y.val = 0 at h
      have hh := congrArg C.S h
      rw [map_add,plus,minus,map_zero] at hh
      have he := sub_eq_zero.mp (show x.val-y.val = 0 by rw [sub_eq_add_neg];exact hh)
      rw [he] at h
      have hz : y.val = 0 := (smul_eq_zero.mp (show (2:ℂ) • y.val = 0 by
        rw [two_smul];exact h)).resolve_left two_ne_zero
      exact Prod.ext (Subtype.ext (he.trans hz)) (Subtype.ext hz)
    · intro v
      obtain ⟨x,y,h⟩ := decompose C v
      exact ⟨(x,y),h.symm⟩)

def pair (C : ClassicalSpace V) : Minus C →ₗ[ℂ] Module.Dual ℂ (Plus C) where
  toFun u := C.B u.val ∘ₗ (Plus C).subtype
  map_add' _ _ := LinearMap.ext fun _ ↦ BilinForm.add_left _ _ _
  map_smul' _ _ := LinearMap.ext fun _ ↦ BilinForm.smul_left _ _ _

include hd

omit [FiniteDimensional ℂ V] in
theorem plus_L : Plus C = C.L.eigenspace I := by
  ext x
  have h : phase C.d = I := by norm_num [phase,hd]
  rw [Plus,mem_eigenspace_iff,mem_eigenspace_iff,C.L_eq_phase_S,h,one_smul]
  exact (smul_right_injective _ I_ne_zero).eq_iff.symm

theorem perfect : Function.Bijective (pair C) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    apply Subtype.ext
    apply C.nondegenerate.1
    intro v
    obtain ⟨x,y,rfl⟩ := decompose C v
    rw [BilinForm.add_right,minus_zero hd (minus u) (minus y),add_zero]
    exact LinearMap.congr_fun hu x
  · intro f
    obtain ⟨l,rfl⟩ := f.exists_extend
    obtain ⟨v,rfl⟩ := (C.B.toDual C.nondegenerate).surjective l
    obtain ⟨x,y,rfl⟩ := decompose C v
    refine ⟨y,LinearMap.ext fun z ↦ ?_⟩
    change C.B y.val z.val = C.B (x.val+y.val) z.val
    rw [BilinForm.add_left,plus_zero hd (plus x) (plus z),zero_add]

def duality (hd : C.d = -1) : Minus C ≃ₗ[ℂ] Module.Dual ℂ (Plus C) :=
  LinearEquiv.ofBijective _ (perfect hd)

end Lift

end Levi

end BMSZ.Cayley
