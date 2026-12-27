import CombUnipotent.Analysis.IntegralLeviConjugate

/-! # Algebraic characters of both orthogonal factors -/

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
variable {v w z : V} {a b c : ℂ}
  (hd : C.d = 1) (hg : C.S v = a • v)
variable (hε : C.ε = 1) (hv : C.B v v ≠ 0)

omit [FiniteDimensional ℂ V] in
include hg in
theorem diff_grade (p : C.complexK) : C.S (p.val v - v) = a • (p.val v - v) := by
  rw [map_sub,grade,hg,map_smul,smul_sub]

omit [FiniteDimensional ℂ V] in
include hd hε in
theorem radical (p : C.complexK)
    (h : ∀ v : V, ∀ a : ℂ, a = 1 ∨ a = -1 → C.S v = a • v →
      C.B (p.val v - v) (p.val v - v) = 0) :
    ∀ v, p.val (p.val v - v) = p.val v - v := by
  let N := p.val.toLinearMap - (1 : Module.End ℂ V)
  have hu (x : V) : C.B (N x) (N x) = 0 := by
    obtain ⟨v,w,hv,hw,rfl⟩ := split C x
    have hv' := hv.trans (one_smul ℂ _).symm
    have hw' := hw.trans (neg_one_smul ℂ _).symm
    have hv₀ : C.B (N v) (N v) = 0 := h v 1 (.inl rfl) hv'
    have hw₀ : C.B (N w) (N w) = 0 := h w (-1) (.inr rfl) hw'
    have hvw : C.B (N v) (N w) = 0 :=
      perp hd (diff_grade hv' p) (diff_grade hw' p) (by norm_num)
    rw [map_add,BilinForm.add_left,BilinForm.add_right,BilinForm.add_right,
      hv₀,hw₀,hvw,symmetric hε (N w),hvw]
    simp
  have hp (x y : V) : C.B (p.val x - x) (p.val y - y) = 0 := by
    have he := hu (x+y)
    rw [map_add,BilinForm.add_left,BilinForm.add_right,BilinForm.add_right,
      hu,hu,symmetric hε (N y),zero_add,add_zero,← two_mul] at he
    exact (mul_eq_zero.mp he).resolve_left two_ne_zero
  intro x
  apply sub_eq_zero.mp
  apply C.nondegenerate.1
  intro y
  obtain ⟨y,rfl⟩ := p.val.surjective y
  have h' := hp x y
  rw [BilinForm.sub_right,sub_eq_zero] at h'
  rw [BilinForm.sub_left,isometry,h',sub_self]

include hd hε in
theorem orthogonal (h : AlgebraicOn χ) : ∃ j k : ℤ, χ = pairDet C j k := by
  obtain ⟨j,k,he⟩ := choose_pair hd hε χ
  refine ⟨j,k,increase fixed ?_⟩
  intro p
  by_cases hn : ∀ v : V, ∀ a : ℂ, a = 1 ∨ a = -1 → C.S v = a • v →
      C.B (p.val v - v) (p.val v - v) = 0
  · have hi := radical hd hε p hn
    have hn' : (p.val.toLinearMap - 1)^2 = 0 := by
      rw [pow_two]
      apply LinearMap.ext
      intro x
      change p.val (p.val x - x) - (p.val x - x) = 0
      exact sub_eq_zero.mpr (hi x)
    left
    change χ p = detOn p.val (C.S.eigenspace 1)^j * detOn p.val (C.S.eigenspace (-1))^k
    rw [h.trivial ⟨2,hn'⟩,det_square (fun x _ ↦ hi x) (grade_stable p 1),
      det_square (fun x _ ↦ hi x) (grade_stable p (-1)),one_zpow,one_zpow,one_mul]
  push Not at hn
  obtain ⟨x,a,ha,hx,hz⟩ := hn
  let q := reflect hd hε (diff_grade hx p) hz
  refine Or.inr ⟨q,he a ha _ _ hz,lt_of_le_of_ne ?_ ?_⟩
  · intro y hy
    have hh := mem_fixed.mp hy
    have hb : C.B (p.val x - x) y = 0 := by
      rw [BilinForm.sub_left,show C.B (p.val x) y = _ from
        (congrArg (C.B (p.val x)) hh.symm).trans (isometry p x y),sub_self]
    rw [mem_fixed]
    change q.val (p.val y) = y
    rw [hh,reflect_apply,hb,mul_zero,zero_smul,add_zero]
  intro hf
  have hi : x ∈ fixed (q*p) := mem_fixed.mpr
    (move hd hε (diff_grade hx p) (isometry p x x) hz)
  have h' := mem_fixed.mp (show x ∈ fixed p by rwa [hf])
  exact hz (by rw [h',sub_self,map_zero])

end Levi

end BMSZ.ClassicalSpace.PolarOrbit.Graded
