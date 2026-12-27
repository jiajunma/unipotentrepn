import CombUnipotent.Analysis.IntegralLeviClassify

/-! # The correction by determinant powers leaves no active sign on alternating rows -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


open SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

open StringSpace OrthogonalFamily

open scoped Classical
variable {l : ℕ} {A : StringFamily C l} {k : Kind}

namespace Levi
open BMSZ.Analysis.SectionTen.Moment
variable {B : Subgroup (V ≃ₗ[ℂ] V)}
  {χ θ : C.complexK →* ℂ} {p q : C.complexK}

theorem alternating_grade (hd : C.d = 1) (hε : C.ε = -1)
    (p : C.complexK) (ha : a = 1 ∨ a = -1) :
    gradeDet C p.val a = 1 := by
  let U := C.S.eigenspace a
  let A := C.B.restrict U
  have hs (x y : U) : A x y = -A y x := by
    change C.B x.val y.val = - C.B y.val x.val
    rw [C.B_swap y.val x.val,hε,neg_one_mul]
  have hr (x : U) (h : ∀ y, A x y = 0) : x = 0 := by
    apply Subtype.ext
    by_contra hn
    obtain ⟨z,hz,hh⟩ := pick_dual (Module.End.mem_eigenspace_iff.mp x.prop) ha hn
    rw [hd,one_mul] at hz
    exact hh (h ⟨z,Module.End.mem_eigenspace_iff.mpr hz⟩)
  have hA : A.Nondegenerate :=
    ⟨hr,fun x h ↦ hr x (fun y ↦ by rw [hs,h y,neg_zero])⟩
  rw [gradeDet,(grade_stable p a).det]
  exact alternating_det hA hs (fun _ _ ↦ isometry p _ _)

theorem corrected (h : AlgebraicOn χ) (a b : ℤ) :
    ∃ j k : ℤ, (C.d = 1 → C.ε = -1 → j = 0 ∧ k = 0) ∧
      ∀ p, χ p = (gradeDet C p.val 1 ^ a * gradeDet C p.val (-1) ^ b) *
        (gradeDet C p.val 1 ^ j * gradeDet C p.val (-1) ^ k) := by
  obtain ⟨m,n,he,hm⟩ := classify h
  by_cases hz : C.d = 1 ∧ C.ε = -1
  · obtain ⟨rfl,rfl⟩ := hm hz.1 hz.2
    refine ⟨0,0,fun _ _ ↦ ⟨rfl,rfl⟩,fun p ↦ ?_⟩
    rw [he]
    change gradeDet C p.val 1 ^ (0:ℤ) * gradeDet C p.val (-1) ^ (0:ℤ) = _
    simp [alternating_grade hz.1 hz.2 p (Or.inl rfl : (1:ℂ) = 1 ∨ (1:ℂ) = -1),
      alternating_grade hz.1 hz.2 p (Or.inr rfl : (-1:ℂ) = 1 ∨ (-1:ℂ) = -1)]
  refine ⟨m-a,n-b,fun hd hε ↦ (hz ⟨hd,hε⟩).elim,fun p ↦ ?_⟩
  rw [he]
  change gradeDet C p.val 1 ^ m * gradeDet C p.val (-1) ^ n = _
  rw [mul_mul_mul_comm (gradeDet C p.val 1 ^ a),
    ← zpow_add₀ (show gradeDet C p.val 1 ≠ 0 from (grade_stable p 1).ne),
    ← zpow_add₀ (show gradeDet C p.val (-1) ≠ 0 from (grade_stable p (-1)).ne),
    add_sub_cancel,add_sub_cancel]

end Levi

end BMSZ.ClassicalSpace.PolarOrbit.Graded
